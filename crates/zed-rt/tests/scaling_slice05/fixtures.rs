use super::*;
use zed_rt::{PamError, RtError, RtHeap, Word};

use super::SumTree;

pub(super) fn build_sum_tree(n: usize) -> Result<SumTree, PamError> {
    PamTree::from_sorted((0..n).map(|i| (i as i64, i as i64 + 1)))
}

pub(super) fn build_utf8_text(target_bytes: usize) -> String {
    let unit = "alpha-\u{00E9}-\u{20AC}-\u{1F600}-";
    let mut s = String::with_capacity(target_bytes + unit.len());
    while s.len() < target_bytes {
        s.push_str(unit);
    }
    s
}

pub(super) struct RopeFixture {
    pub(super) heap: RtHeap,
    pub(super) rope: Word,
    pub(super) chars: u64,
    pub(super) total_bytes: u64,
    pub(super) boundaries: Vec<u64>,
    pub(super) text_bytes: Vec<u8>,
    pub(super) produced: Vec<Word>,
}

impl RopeFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture queries raw rope Word on own RtHeap"
    )]
    pub(super) fn new(target_bytes: usize, reserve_produced: usize) -> Result<Self, RtError> {
        let text = build_utf8_text(target_bytes);
        let mut boundaries = Vec::new();
        for (idx, _) in text.char_indices() {
            if idx > 0 && idx < text.len() {
                boundaries.push(idx as u64);
            }
        }
        let mut heap = RtHeap::new();
        let rope = heap.alloc_rope_str(&text)?;
        // SAFETY: `rope` was just allocated in `heap`.
        let chars = unsafe { heap.rope_char_len(rope)? };
        assert!(chars > 0);
        let total_bytes = text.len() as u64;
        Ok(Self {
            heap,
            rope,
            chars,
            total_bytes,
            boundaries,
            text_bytes: text.into_bytes(),
            produced: Vec::with_capacity(reserve_produced),
        })
    }
}

impl Drop for RopeFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own raw rope Words on Drop"
    )]
    fn drop(&mut self) {
        // SAFETY: Every produced Word and `self.rope` belong to `self.heap` and are released once.
        unsafe {
            for w in self.produced.drain(..) {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
            if !self.rope.is_unit() {
                assert_eq!(self.heap.dec_rc(self.rope), Ok(()));
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

pub(super) struct BytesPairFixture {
    pub(super) heap: RtHeap,
    pub(super) wa: Word,
    pub(super) wb: Word,
    pub(super) len: usize,
    pub(super) produced: Vec<Word>,
}

impl BytesPairFixture {
    pub(super) fn new(len: usize) -> Result<Self, RtError> {
        let mut heap = RtHeap::new();
        let wa = heap.alloc_bytes(&vec![0x5Au8; len])?;
        let wb = heap.alloc_bytes(&vec![0xA5u8; len])?;
        Ok(Self {
            heap,
            wa,
            wb,
            len,
            produced: Vec::with_capacity(32),
        })
    }
}

impl Drop for BytesPairFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own raw Bytes Words on Drop"
    )]
    fn drop(&mut self) {
        // SAFETY: Every Word belongs to `self.heap` and is released once on Drop.
        unsafe {
            for w in self.produced.drain(..) {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
            for w in [self.wa, self.wb] {
                if !w.is_unit() {
                    assert_eq!(self.heap.dec_rc(w), Ok(()));
                }
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

pub(super) struct RecordFixture {
    pub(super) heap: RtHeap,
    pub(super) rec: Word,
    pub(super) ops: usize,
}

impl RecordFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture builds unique Record Word on own RtHeap"
    )]
    pub(super) fn new(ops: usize) -> Result<Self, RtError> {
        let mut heap = RtHeap::new();
        let fields: Vec<(u32, Word)> = (0..16u32)
            .map(|k| (k * 3, Word::int(i64::from(k))))
            .collect();
        // SAFETY: All Words belong exclusively to `heap` and `tmp` is released immediately.
        let rec = unsafe {
            let tmp = heap.alloc_tuple(&[])?;
            heap.dec_rc(tmp)?;
            heap.alloc_record(&fields)?
        };
        Ok(Self { heap, rec, ops })
    }
}

impl Drop for RecordFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own raw Record Word on Drop"
    )]
    fn drop(&mut self) {
        // SAFETY: `self.rec` belongs to `self.heap` and is released once on Drop.
        unsafe {
            if !self.rec.is_unit() {
                assert_eq!(self.heap.dec_rc(self.rec), Ok(()));
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

pub(super) struct SharedChainFixture {
    pub(super) heap: RtHeap,
    pub(super) dag_a: Word,
    pub(super) dag_b: Word,
    pub(super) rep_a: Word,
    pub(super) rep_b: Word,
}

impl SharedChainFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture builds two independently allocated equal DAGs on own RtHeap"
    )]
    fn build_binary_dag(heap: &mut RtHeap, depth: usize) -> Result<Word, RtError> {
        // SAFETY: All tuples belong exclusively to `heap`; previous handles are decremented once retained.
        unsafe {
            let mut cur = heap.alloc_tuple(&[Word::int(17), Word::int(42)])?;
            for _ in 1..depth {
                let next = heap.alloc_tuple(&[cur, cur])?;
                heap.dec_rc(cur)?;
                cur = next;
            }
            Ok(cur)
        }
    }

    #[expect(
        unsafe_code,
        reason = "benchmark fixture builds two independently allocated equal DAGs on own RtHeap"
    )]
    pub(super) fn new(n: usize) -> Result<Self, RtError> {
        let mut heap = RtHeap::new();
        // SAFETY: All tuples and arrays are allocated and released exclusively within `heap`.
        unsafe {
            let dag_a = Self::build_binary_dag(&mut heap, n)?;
            let dag_b = Self::build_binary_dag(&mut heap, n)?;
            assert_ne!(
                dag_a, dag_b,
                "independent equal binary DAG roots must have distinct addresses"
            );

            let row: Vec<Word> = (0..n as i64).map(Word::int).collect();
            let x_a = heap.alloc_array(&row)?;
            let x_b = heap.alloc_array(&row)?;
            assert_ne!(
                x_a, x_b,
                "independent repeated payload arrays must have distinct addresses"
            );
            let rep_a = heap.alloc_array(&vec![x_a; n])?;
            let rep_b = heap.alloc_array(&vec![x_b; n])?;
            heap.dec_rc(x_a)?;
            heap.dec_rc(x_b)?;
            Ok(Self {
                heap,
                dag_a,
                dag_b,
                rep_a,
                rep_b,
            })
        }
    }
}

impl Drop for SharedChainFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own raw DAG Words on Drop"
    )]
    fn drop(&mut self) {
        // SAFETY: All four root Words belong to `self.heap` and are released once on Drop.
        unsafe {
            for w in [self.dag_a, self.dag_b, self.rep_a, self.rep_b] {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}
