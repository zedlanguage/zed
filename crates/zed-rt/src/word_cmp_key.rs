//! Orderable-key validation for canonical runtime collections (`PMap`, `PSet`, `cmp_words`).
//!
//! Rejects [`ObjTag::Closure`] anywhere inside a key — including nested inside tuples,
//! arrays, persistent vectors, records, maps, sets, or tagged atom payloads — via an
//! iterative `O(V + E)` DAG walk with a visited set so shared DAGs never blow up.

use std::hash::{Hash, Hasher};

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::word::{Word, tag};

/// Deterministic lookup-only pointer/address hasher (`O(1)` DAG memoization; never iterated).
#[derive(Default)]
struct PtrHasher(u64);

impl Hasher for PtrHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }
}

fn hash_key<T: Hash>(key: &T) -> usize {
    let mut h = PtrHasher(0);
    key.hash(&mut h);
    let x = h.finish();
    (x ^ (x >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd) as usize
}

/// Deterministic zero-dependency open-addressed set for `O(1)` DAG visited/memo
/// lookups.
///
/// Never iterated, so bucket layout is unobservable. Implemented locally rather
/// than reusing `zed_hash::FastHashSet` because `zed-rt` is a standalone
/// `< 1 MB` runtime crate with zero workspace-crate dependencies (enforced by
/// the 6-layer crate DAG in `xtask check-dag`).
pub(crate) struct PtrSet<T> {
    slots: Vec<Option<T>>,
    len: usize,
}

impl<T> Default for PtrSet<T> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }
}

impl<T: Copy + Eq + Hash> PtrSet<T> {
    #[inline]
    pub(crate) fn contains(&self, key: &T) -> bool {
        if self.slots.is_empty() {
            return false;
        }
        let mask = self.slots.len() - 1;
        let mut idx = hash_key(key) & mask;
        loop {
            match self.slots[idx] {
                Some(ref k) if k == key => return true,
                Some(_) => idx = (idx + 1) & mask,
                None => return false,
            }
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: T) -> bool {
        if self.len.saturating_mul(10) >= self.slots.len().saturating_mul(7) {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut idx = hash_key(&key) & mask;
        loop {
            match self.slots[idx] {
                Some(ref k) if *k == key => return false,
                Some(_) => idx = (idx + 1) & mask,
                None => {
                    self.slots[idx] = Some(key);
                    self.len += 1;
                    return true;
                }
            }
        }
    }

    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() {
            16
        } else {
            self.slots.len() * 2
        };
        let mut next = vec![None; new_cap];
        let mask = new_cap - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut idx = hash_key(&entry) & mask;
            while next[idx].is_some() {
                idx = (idx + 1) & mask;
            }
            next[idx] = Some(entry);
        }
        self.slots = next;
    }
}

pub(crate) fn tag_rank(word: Word, heap_tag: Option<ObjTag>) -> u8 {
    match word.tag {
        tag::UNIT => 0,
        tag::BOOL => 1,
        tag::INT => 2,
        tag::F64 => 3,
        tag::ATOM => 4,
        tag::HEAP_PTR => match heap_tag {
            Some(ObjTag::BigInt) => 2,
            Some(ObjTag::AtomPayload) => 4,
            Some(ObjTag::RopeLeaf | ObjTag::RopeConcat) => 5,
            Some(ObjTag::BytesBuf | ObjTag::BytesSlice) => 6,
            Some(ObjTag::Tuple) => 7,
            Some(ObjTag::Array | ObjTag::PVecRoot | ObjTag::PamSeq) => 8,
            Some(ObjTag::Record) => 9,
            // `Set(K)` denotes the partial self-map `K ->? K` (`design/03-02`, `design/04-01`).
            Some(ObjTag::PMap | ObjTag::PSet) => 10,
            Some(ObjTag::IntervalSet) => 11,
            _ => 12,
        },
        _ => 13,
    }
}

fn is_leaf_orderable(tag: ObjTag) -> bool {
    matches!(
        tag,
        ObjTag::BigInt
            | ObjTag::RopeLeaf
            | ObjTag::RopeConcat
            | ObjTag::BytesBuf
            | ObjTag::BytesSlice
            | ObjTag::Range
            | ObjTag::IntervalSet
    )
}

impl RtHeap {
    /// Verifies that `word` contains no [`ObjTag::Closure`] at any depth.
    ///
    /// Zero-allocation `O(1)` fast path for scalars, bigints, ropes, bytes, and ranges;
    /// iterative `O(V + E)` visited-set walk for compound containers.
    pub(crate) fn validate_orderable_key(&self, word: Word) -> Result<(), RtError> {
        let mut visited: PtrSet<usize> = PtrSet::default();
        let mut stack: Vec<Word> = Vec::new();
        self.validate_orderable_key_into(word, &mut visited, &mut stack)
    }

    /// Validates `word` reusing caller-owned `visited` and `stack` buffers so repeated
    /// or chained shared DAG comparisons validate each reachable heap node at most once.
    pub(crate) fn validate_orderable_key_into(
        &self,
        word: Word,
        visited: &mut PtrSet<usize>,
        stack: &mut Vec<Word>,
    ) -> Result<(), RtError> {
        if word.is_scalar() {
            return Ok(());
        }
        let root_ptr = Self::ptr_of(word)?;
        let root_addr = root_ptr.as_ptr() as usize;
        let root_tag = self.header_ref(root_ptr).tag;
        if is_leaf_orderable(root_tag) || visited.contains(&root_addr) {
            return Ok(());
        }
        stack.clear();
        stack.push(word);
        while let Some(cur) = stack.pop() {
            if cur.is_scalar() {
                continue;
            }
            let ptr = Self::ptr_of(cur)?;
            let hdr = self.header_ref(ptr);
            if hdr.tag == ObjTag::Closure {
                return Err(RtError::TagMismatch {
                    expected: ObjTag::Tuple,
                    actual: ObjTag::Closure,
                });
            }
            if is_leaf_orderable(hdr.tag) || !visited.insert(ptr.as_ptr() as usize) {
                continue;
            }
            match hdr.tag {
                ObjTag::AtomPayload | ObjTag::PMap | ObjTag::PSet | ObjTag::PamSeq => {
                    stack.push(self.words_slice_raw(ptr, 1)[0]);
                }
                ObjTag::Tuple | ObjTag::Array | ObjTag::PVecNode => {
                    stack.extend_from_slice(self.words_slice_raw(ptr, hdr.len as usize));
                }
                ObjTag::PVecRoot => {
                    let body = *self.pvec_root_ref(ptr);
                    stack.extend([body.root, body.tail]);
                }
                ObjTag::Record => {
                    for field in self.record_slice_raw(ptr, hdr.len as usize) {
                        stack.push(field.value);
                    }
                }
                ObjTag::PMapNode => {
                    let b = *self.pmap_node_ref(ptr);
                    stack.extend([b.left, b.right, b.key, b.val]);
                }
                ObjTag::PamSeqNode => {
                    let b = *self.pam_seq_node_ref(ptr);
                    stack.extend([b.left, b.right, b.val]);
                }
                _ => {}
            }
        }
        Ok(())
    }
}
