//! Orderable-key validation for canonical runtime collections (`PMap`, `PSet`, `cmp_words`).
//!
//! Rejects [`ObjTag::Closure`] anywhere inside a key — including nested inside tuples,
//! arrays, persistent vectors, records, maps, sets, or tagged atom payloads — via an
//! iterative `O(V + E)` DAG walk with a visited set so shared DAGs never blow up.

use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::word::{Word, tag};

/// Deterministic lookup-only pointer/address hasher (`O(1)` DAG memoization; never iterated).
#[derive(Default)]
pub(crate) struct PtrHasher(u64);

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

pub(crate) type PtrSet<T> = HashSet<T, BuildHasherDefault<PtrHasher>>;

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
