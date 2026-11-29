//! Standalone minimal Zed runtime: C-ABI [`Word`], precise acyclic RC [`Heap`],
//! and an explicit [`Scheduler`] interface for future heartbeat work-stealing.
//!
//! Intentionally depends on **zero compiler, kernel, or Cranelift crates** so
//! compiled Zed executables stay tiny and decoupled from the compiler.

use thiserror::Error;

/// Canonical quiet NaN bit pattern for `f64` values in [`Word`].
pub const CANON_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Runtime error returned by checked heap operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RtError {
    /// Attempted to access a freed or stale heap handle.
    #[error("use of freed heap cell at slot {slot}")]
    UseAfterFree {
        /// Slot index in the heap table.
        slot: usize,
    },
    /// Reference count overflowed `u64::MAX`.
    #[error("reference count overflow at slot {slot}")]
    RefCountOverflow {
        /// Slot index in the heap table.
        slot: usize,
    },
}

/// Tag values for [`Word`].
pub mod tag {
    /// Unit `()`.
    pub const UNIT: u64 = 0;
    /// Boolean (`0` or `1`).
    pub const BOOL: u64 = 1;
    /// 64-bit signed integer stored directly in `payload`.
    pub const INT: u64 = 2;
    /// IEEE-754 `f64` (canonicalized NaN) stored as raw bits in `payload`.
    pub const F64: u64 = 3;
    /// Heap cell handle (`low 32 = slot, high 32 = generation`).
    pub const CELL: u64 = 4;
    /// Runtime failure / error sentinel.
    pub const ERR: u64 = 5;
}

/// C-ABI 128-bit tagged value word passed between generated native code and `zed-rt`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Word {
    /// Value discriminant tag (see [`tag`]).
    pub tag: u64,
    /// Immediate scalar payload or generational cell handle.
    pub payload: u64,
}

impl Word {
    /// Unit value `()`.
    #[must_use]
    pub const fn unit() -> Self {
        Self {
            tag: tag::UNIT,
            payload: 0,
        }
    }

    /// Boolean value word.
    #[must_use]
    pub const fn bool(value: bool) -> Self {
        Self {
            tag: tag::BOOL,
            payload: value as u64,
        }
    }

    /// 64-bit signed integer word.
    #[must_use]
    pub const fn int(value: i64) -> Self {
        Self {
            tag: tag::INT,
            payload: value.cast_unsigned(),
        }
    }

    /// Canonical-NaN `f64` word.
    #[must_use]
    pub fn f64(value: f64) -> Self {
        let bits = if value.is_nan() {
            CANON_NAN_BITS
        } else {
            value.to_bits()
        };
        Self {
            tag: tag::F64,
            payload: bits,
        }
    }

    /// Extracts an `i64` if this word is tagged [`tag::INT`].
    #[must_use]
    pub const fn as_int(self) -> Option<i64> {
        if self.tag == tag::INT {
            Some(self.payload.cast_signed())
        } else {
            None
        }
    }

    /// Extracts a `bool` if this word is tagged [`tag::BOOL`].
    #[must_use]
    pub const fn as_bool(self) -> Option<bool> {
        if self.tag == tag::BOOL {
            Some(self.payload != 0)
        } else {
            None
        }
    }

    /// Packs a heap slot index and generation into a [`tag::CELL`] word.
    #[must_use]
    pub const fn cell(slot: u32, generation: u32) -> Self {
        Self {
            tag: tag::CELL,
            payload: (slot as u64) | ((generation as u64) << 32),
        }
    }

    /// Returns `(slot, generation)` when tagged [`tag::CELL`].
    #[must_use]
    pub const fn as_cell(self) -> Option<(usize, u32)> {
        if self.tag == tag::CELL {
            let slot = (self.payload & 0xffff_ffff) as usize;
            let gen_num = (self.payload >> 32) as u32;
            Some((slot, gen_num))
        } else {
            None
        }
    }
}

/// Heap-allocated value object managed by exact reference counting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CellPayload {
    /// Immutable UTF-8 string.
    Str(String),
    /// Fixed-length tuple of value words.
    Tuple(Box<[Word]>),
}

#[derive(Clone, Debug)]
struct Slot {
    generation: u32,
    refcount: u64,
    payload: Option<CellPayload>,
}

/// Exact, pause-free reference-counted heap for acyclic values.
///
/// Iterative drop stack (`drop_work`) guarantees `O(1)` native stack usage
/// even when releasing deeply nested structures.
#[derive(Debug, Default)]
pub struct Heap {
    slots: Vec<Slot>,
    free: Vec<u32>,
    live: u64,
    drop_work: Vec<Word>,
}

impl Heap {
    /// Creates an empty runtime heap.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            free: Vec::new(),
            live: 0,
            drop_work: Vec::new(),
        }
    }

    /// Returns the number of currently live heap cells.
    #[must_use]
    pub const fn live_cells(&self) -> u64 {
        self.live
    }

    /// Allocates a new cell with reference count 1.
    pub fn alloc(&mut self, payload: CellPayload) -> Word {
        self.live = self.live.saturating_add(1);
        if let Some(slot_u32) = self.free.pop() {
            let idx = slot_u32 as usize;
            if let Some(slot) = self.slots.get_mut(idx) {
                slot.refcount = 1;
                slot.payload = Some(payload);
                return Word::cell(slot_u32, slot.generation);
            }
        }
        let slot_u32 = u32::try_from(self.slots.len()).unwrap_or(u32::MAX);
        self.slots.push(Slot {
            generation: 0,
            refcount: 1,
            payload: Some(payload),
        });
        Word::cell(slot_u32, 0)
    }

    /// Borrows the live payload of `word`, or returns `None` for non-cell scalars.
    pub fn get(&self, word: Word) -> Result<Option<&CellPayload>, RtError> {
        let Some((slot_idx, gen_num)) = word.as_cell() else {
            return Ok(None);
        };
        match self.slots.get(slot_idx) {
            Some(slot) if slot.generation == gen_num && slot.payload.is_some() => {
                Ok(slot.payload.as_ref())
            }
            _ => Err(RtError::UseAfterFree { slot: slot_idx }),
        }
    }

    /// Increments the reference count of a cell word (no-op for scalars).
    pub fn inc(&mut self, word: Word) -> Result<(), RtError> {
        let Some((slot_idx, gen_num)) = word.as_cell() else {
            return Ok(());
        };
        let Some(slot) = self.slots.get_mut(slot_idx) else {
            return Err(RtError::UseAfterFree { slot: slot_idx });
        };
        if slot.generation != gen_num || slot.payload.is_none() {
            return Err(RtError::UseAfterFree { slot: slot_idx });
        }
        slot.refcount = slot
            .refcount
            .checked_add(1)
            .ok_or(RtError::RefCountOverflow { slot: slot_idx })?;
        Ok(())
    }

    /// Decrements the reference count of `word`, iteratively freeing any
    /// sub-structures whose count reaches zero.
    pub fn dec(&mut self, word: Word) -> Result<(), RtError> {
        self.drop_work.clear();
        self.drop_work.push(word);
        while let Some(current) = self.drop_work.pop() {
            let Some((slot_idx, gen_num)) = current.as_cell() else {
                continue;
            };
            let Some(slot) = self.slots.get_mut(slot_idx) else {
                return Err(RtError::UseAfterFree { slot: slot_idx });
            };
            if slot.generation != gen_num || slot.payload.is_none() {
                return Err(RtError::UseAfterFree { slot: slot_idx });
            }
            if slot.refcount > 1 {
                slot.refcount -= 1;
                continue;
            }
            let freed = slot.payload.take();
            slot.refcount = 0;
            self.live = self.live.saturating_sub(1);
            if let Some(next_gen) = slot.generation.checked_add(1) {
                slot.generation = next_gen;
                if let Ok(slot_u32) = u32::try_from(slot_idx) {
                    self.free.push(slot_u32);
                }
            }
            if let Some(CellPayload::Tuple(items)) = freed {
                self.drop_work.extend_from_slice(&items);
            }
        }
        Ok(())
    }
}

/// Execution scheduler trait allowing serial execution today and heartbeat
/// work-stealing in later layers without changing callers.
pub trait Scheduler {
    /// Runs two independent computations and returns both results.
    fn join<A, B, FA, FB>(&self, fa: FA, fb: FB) -> (A, B)
    where
        FA: FnOnce() -> A + Send,
        FB: FnOnce() -> B + Send,
        A: Send,
        B: Send;
}

/// Deterministic single-threaded baseline scheduler.
#[derive(Clone, Copy, Debug, Default)]
pub struct SerialScheduler;

impl Scheduler for SerialScheduler {
    fn join<A, B, FA, FB>(&self, fa: FA, fb: FB) -> (A, B)
    where
        FA: FnOnce() -> A + Send,
        FB: FnOnce() -> B + Send,
        A: Send,
        B: Send,
    {
        (fa(), fb())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn word_round_trips_scalars_and_canonical_nan() {
        assert_eq!(Word::unit().tag, tag::UNIT);
        assert_eq!(Word::unit().as_int(), None);
        assert_eq!(Word::unit().as_bool(), None);
        assert_eq!(Word::int(-42).as_int(), Some(-42));
        assert_eq!(Word::bool(true).as_bool(), Some(true));
        assert_eq!(Word::f64(1.5).payload, 1.5f64.to_bits());
        assert_eq!(Word::f64(f64::NAN).payload, CANON_NAN_BITS);
        let pair = SerialScheduler.join(|| 10, || 20);
        assert_eq!(pair, (10, 20));
    }

    #[test]
    fn heap_counts_references_reuses_slots_and_detects_use_after_free() {
        let mut heap = Heap::new();
        assert_eq!(heap.get(Word::int(5)), Ok(None));
        assert_eq!(heap.inc(Word::int(5)), Ok(()));
        assert_eq!(heap.dec(Word::int(5)), Ok(()));

        let s = heap.alloc(CellPayload::Str("hello".to_owned()));
        assert!(matches!(heap.get(s), Ok(Some(CellPayload::Str(_)))));
        let tup = heap.alloc(CellPayload::Tuple(vec![s, Word::int(7)].into_boxed_slice()));
        assert_eq!(heap.live_cells(), 2);

        heap.inc(s).unwrap();
        heap.dec(tup).unwrap();
        assert_eq!(heap.live_cells(), 1);
        assert!(matches!(heap.get(tup), Err(RtError::UseAfterFree { .. })));
        assert!(matches!(heap.inc(tup), Err(RtError::UseAfterFree { .. })));

        // Reallocate reuses freed slot with incremented generation.
        let reused = heap.alloc(CellPayload::Str("world".to_owned()));
        assert_ne!(reused, tup);
        heap.dec(reused).unwrap();

        heap.dec(s).unwrap();
        assert_eq!(heap.live_cells(), 0);
        assert!(matches!(heap.dec(s), Err(RtError::UseAfterFree { .. })));
        assert!(matches!(
            heap.inc(Word::cell(99, 0)),
            Err(RtError::UseAfterFree { slot: 99 })
        ));
        assert!(matches!(
            heap.dec(Word::cell(99, 0)),
            Err(RtError::UseAfterFree { slot: 99 })
        ));
    }
}
