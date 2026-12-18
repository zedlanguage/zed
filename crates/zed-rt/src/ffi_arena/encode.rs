//! Strictly iterative `O(N)` DAG-preserving serializer from [`RtHeap`] values
//! into a single contiguous [`FfiArenaBuf`] (`design/05-06 §9.3`).

#![forbid(unsafe_code)]

use crate::heap::{ObjTag, RtHeap};
use crate::owned::WordRef;
use crate::word::tag;

use super::codec::{
    ARENA_HEADER_BYTES, ARENA_MAGIC, ARENA_NODE_BYTES, ARENA_VERSION, ArenaKind, ArenaNode,
    FfiArenaBuf, FfiArenaError, FfiArenaLimits, FfiArenaStats, U64NodeMap, compute_arena_digest,
};

pub(super) enum EncTask<'a> {
    Visit {
        word: WordRef<'a>,
        depth: usize,
    },
    EmitContainer {
        heap_key: u64,
        kind: ArenaKind,
        child_count: usize,
        atom_id: u32,
        record_syms: Vec<u32>,
    },
}

pub(super) struct ArenaEncoder<'a> {
    pub(super) heap: &'a RtHeap,
    limits: FfiArenaLimits,
    memo: U64NodeMap,
    nodes: Vec<ArenaNode>,
    pub(super) payload: Vec<u8>,
    unique_heap_nodes: u32,
    shared_edges: u64,
}

/// Serializes `root` from `heap` into a single contiguous, DAG-preserving
/// [`FfiArenaBuf`] in strictly iterative `O(N)` time and `O(N)` space.
///
/// Shared heap sub-DAGs are memoized by runtime address so a diamond DAG of
/// depth `k` with `2^k` logical paths emits only `O(k)` nodes and bytes.
pub fn encode_dag_arena(
    heap: &RtHeap,
    root: WordRef<'_>,
    limits: &FfiArenaLimits,
) -> Result<FfiArenaBuf, FfiArenaError> {
    if !heap.owns_word_ref(root) {
        return Err(FfiArenaError::Runtime(crate::heap::RtError::RefCount {
            reason: "heap word reference does not belong to this RtHeap",
        }));
    }
    let mut enc = ArenaEncoder {
        heap,
        limits: *limits,
        memo: U64NodeMap::with_capacity(64),
        nodes: Vec::with_capacity(32),
        payload: Vec::with_capacity(128),
        unique_heap_nodes: 0,
        shared_edges: 0,
    };
    let mut stack: Vec<EncTask<'_>> = vec![EncTask::Visit {
        word: root,
        depth: 0,
    }];
    let mut emitted: Vec<u32> = Vec::with_capacity(32);

    while let Some(task) = stack.pop() {
        match task {
            EncTask::Visit { word, depth } => {
                enc.visit_word(word, depth, &mut stack, &mut emitted)?;
            }
            EncTask::EmitContainer {
                heap_key,
                kind,
                child_count,
                atom_id,
                record_syms,
            } => {
                enc.emit_container(
                    heap_key,
                    kind,
                    child_count,
                    atom_id,
                    &record_syms,
                    &mut emitted,
                )?;
            }
        }
    }

    let root_id = emitted.pop().unwrap_or(0);
    Ok(enc.finish(root_id))
}

impl<'a> ArenaEncoder<'a> {
    fn check_node_budget(&self) -> Result<u32, FfiArenaError> {
        let next = self.nodes.len();
        if next >= self.limits.max_nodes as usize {
            return Err(FfiArenaError::LimitExceeded {
                kind: "max_nodes",
                actual: next.saturating_add(1),
                limit: self.limits.max_nodes as usize,
            });
        }
        Ok(next as u32)
    }

    pub(super) fn check_byte_budget(&self, extra_payload: usize) -> Result<(), FfiArenaError> {
        let eff_limit = self.limits.max_bytes.min(u32::MAX as usize);
        let node_bytes = self
            .nodes
            .len()
            .saturating_add(1)
            .saturating_mul(ARENA_NODE_BYTES);
        let total = ARENA_HEADER_BYTES
            .saturating_add(node_bytes)
            .saturating_add(self.payload.len())
            .saturating_add(extra_payload);
        if total > eff_limit {
            return Err(FfiArenaError::LimitExceeded {
                kind: "max_bytes",
                actual: total,
                limit: eff_limit,
            });
        }
        Ok(())
    }

    pub(super) fn check_children_budget(&self, count: usize) -> Result<(), FfiArenaError> {
        if count > self.limits.max_children_per_node as usize {
            return Err(FfiArenaError::LimitExceeded {
                kind: "max_children_per_node",
                actual: count,
                limit: self.limits.max_children_per_node as usize,
            });
        }
        Ok(())
    }

    pub(super) fn push_node(
        &mut self,
        node: ArenaNode,
        heap_key: Option<u64>,
    ) -> Result<u32, FfiArenaError> {
        let id = self.check_node_budget()?;
        self.check_byte_budget(0)?;
        self.nodes.push(node);
        if let Some(k) = heap_key {
            self.memo.insert(k, id);
            self.unique_heap_nodes = self.unique_heap_nodes.saturating_add(1);
        }
        Ok(id)
    }

    fn visit_word(
        &mut self,
        word: WordRef<'a>,
        depth: usize,
        stack: &mut Vec<EncTask<'a>>,
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        if depth > self.limits.max_depth {
            return Err(FfiArenaError::LimitExceeded {
                kind: "max_depth",
                actual: depth,
                limit: self.limits.max_depth,
            });
        }
        if word.is_small_str() {
            let s = self.heap.inspect_rope_to_string(word)?;
            return self.emit_str_opt(None, &s, emitted);
        }
        if word.is_small_bytes() {
            let bytes = self.heap.inspect_bytes(word)?;
            return self.emit_bytes_opt(None, &bytes, emitted);
        }
        let (kind, flags, meta, data_a) = match word.tag() {
            tag::UNIT => (ArenaKind::Unit, 0, 0, 0),
            tag::BOOL => (ArenaKind::Bool, u8::from(word.payload_bits() != 0), 0, 0),
            tag::INT => (ArenaKind::Int, 0, 0, word.payload_bits()),
            tag::F64 => (ArenaKind::F64, 0, 0, word.payload_bits()),
            tag::ATOM => (ArenaKind::Atom, 0, word.as_atom().unwrap_or(0), 0),
            _ => return self.visit_heap_obj(word, depth, stack, emitted),
        };
        let id = self.push_scalar(kind, flags, meta, data_a)?;
        emitted.push(id);
        Ok(())
    }

    fn push_scalar(
        &mut self,
        kind: ArenaKind,
        flags: u8,
        meta: u32,
        data_a: u64,
    ) -> Result<u32, FfiArenaError> {
        self.push_node(
            ArenaNode {
                kind,
                flags,
                aux: 0,
                meta,
                data_a,
                data_b: 0,
            },
            None,
        )
    }

    fn visit_heap_obj(
        &mut self,
        word: WordRef<'a>,
        depth: usize,
        stack: &mut Vec<EncTask<'a>>,
        emitted: &mut Vec<u32>,
    ) -> Result<(), FfiArenaError> {
        let heap_key = word.payload_bits();
        if let Some(existing) = self.memo.get(heap_key) {
            self.shared_edges = self.shared_edges.saturating_add(1);
            emitted.push(existing);
            return Ok(());
        }
        let obj_tag = self.heap.inspect_obj_tag(word)?;
        match obj_tag {
            ObjTag::RopeLeaf | ObjTag::RopeConcat => {
                let raw_w = self.heap.check_ref(word)?;
                let byte_len = self.heap.rope_byte_len_inner(raw_w)?;
                let extra = usize::try_from(byte_len.saturating_add(1)).unwrap_or(usize::MAX);
                self.check_byte_budget(extra)?;
                let s = self.heap.inspect_rope_to_string(word)?;
                self.emit_str(heap_key, &s, emitted)
            }
            ObjTag::BytesSlice => {
                let bytes = self.heap.inspect_bytes(word)?;
                self.emit_bytes(heap_key, &bytes, emitted)
            }
            ObjTag::BigInt => {
                let (sign, limbs) = self.heap.inspect_bigint(word)?;
                self.emit_bigint(heap_key, sign, limbs, emitted)
            }
            ObjTag::Range => {
                let rb = self.heap.inspect_range(word)?;
                self.emit_range(heap_key, rb.start, rb.end, rb.step, rb.flags as u8, emitted)
            }
            ObjTag::Tuple
            | ObjTag::Array
            | ObjTag::FlatI64
            | ObjTag::FlatF64
            | ObjTag::PVecRoot
            | ObjTag::PamSeq
            | ObjTag::PSet => {
                let (kind, items_res) = match obj_tag {
                    ObjTag::Tuple => (ArenaKind::Tuple, self.heap.inspect_tuple_items(word)),
                    ObjTag::Array => (ArenaKind::Array, self.heap.inspect_array_items(word)),
                    ObjTag::FlatI64 | ObjTag::FlatF64 => {
                        (ArenaKind::PVec, self.heap.inspect_flat_items(word))
                    }
                    ObjTag::PVecRoot => (ArenaKind::PVec, self.heap.inspect_pvec_items(word)),
                    ObjTag::PamSeq => (ArenaKind::PVec, self.heap.inspect_pam_seq_items(word)),
                    _ => (ArenaKind::PSet, self.heap.inspect_pset_items(word)),
                };
                let items = items_res?;
                self.schedule_seq(heap_key, kind, items, depth, stack)
            }
            ObjTag::PMap | ObjTag::FlatMap => {
                let entries = self.heap.inspect_pmap_entries(word)?;
                self.schedule_pmap(heap_key, entries, depth, stack)
            }
            ObjTag::Record => {
                let fields = self.heap.inspect_record_fields(word)?;
                self.schedule_record(heap_key, fields, depth, stack)
            }
            ObjTag::AtomPayload => {
                let (atom_id, payload) = self.heap.inspect_atom_payload(word)?;
                self.schedule_atom_payload(heap_key, atom_id, payload, depth, stack);
                Ok(())
            }
            other => Err(FfiArenaError::UnsupportedObjectTag(other)),
        }
    }

    fn schedule_atom_payload(
        &self,
        heap_key: u64,
        atom_id: u32,
        payload: WordRef<'a>,
        depth: usize,
        stack: &mut Vec<EncTask<'a>>,
    ) {
        stack.push(EncTask::EmitContainer {
            heap_key,
            kind: ArenaKind::AtomPayload,
            child_count: 1,
            atom_id,
            record_syms: Vec::new(),
        });
        stack.push(EncTask::Visit {
            word: payload,
            depth: depth + 1,
        });
    }

    fn finish(self, root_id: u32) -> FfiArenaBuf {
        let node_count = self.nodes.len() as u32;
        let payload_offset = ARENA_HEADER_BYTES + self.nodes.len() * ARENA_NODE_BYTES;
        let total_bytes = payload_offset + self.payload.len();
        let mut bytes = Vec::with_capacity(total_bytes);
        bytes.extend_from_slice(&ARENA_MAGIC);
        bytes.extend_from_slice(&ARENA_VERSION.to_le_bytes());
        bytes.extend_from_slice(&0u32.to_le_bytes());
        bytes.extend_from_slice(&node_count.to_le_bytes());
        bytes.extend_from_slice(&root_id.to_le_bytes());
        bytes.extend_from_slice(&(payload_offset as u64).to_le_bytes());
        bytes.extend_from_slice(&[0u8; 32]);
        for node in self.nodes {
            node.write_le(&mut bytes);
        }
        bytes.extend_from_slice(&self.payload);
        let digest = compute_arena_digest(&bytes[0..32], &bytes[ARENA_HEADER_BYTES..]);
        bytes[32..64].copy_from_slice(&digest);
        let stats = FfiArenaStats {
            node_count,
            unique_heap_nodes: self.unique_heap_nodes,
            shared_edges: self.shared_edges,
            total_bytes,
            payload_bytes: self.payload.len(),
        };
        FfiArenaBuf::from_parts(bytes, stats)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ffi_arena::decode::decode_dag_arena;
    use crate::owned::OwnedWord;
    use crate::word::Word;

    #[test]
    fn pam_seq_encodes_and_decodes_cleanly() {
        let mut src = RtHeap::new();
        let raw = src
            .alloc_pam_seq_inner(&[Word::int(10), Word::int(20), Word::int(30)])
            .expect("pam_seq alloc");
        let owned = OwnedWord::heap_word(src.heap_id(), raw);
        let wref = owned.as_ref(&src).expect("word ref");
        let buf = encode_dag_arena(&src, wref, &FfiArenaLimits::DEFAULT).expect("encode pam_seq");
        let mut dst = RtHeap::new();
        let decoded =
            decode_dag_arena(&mut dst, buf.as_bytes(), &FfiArenaLimits::DEFAULT).expect("decode");
        let dref = decoded.as_ref(&dst).expect("decoded ref");
        let items = dst.inspect_pvec_items(dref).expect("pvec items");
        assert_eq!(items.len(), 3);
        assert_eq!(items[0].as_int(), Some(10));
        assert_eq!(items[1].as_int(), Some(20));
        assert_eq!(items[2].as_int(), Some(30));
        src.release(owned).expect("release src");
        dst.release(decoded).expect("release dst");
        assert_eq!(src.live_objects(), 0);
        assert_eq!(dst.live_objects(), 0);
    }

    #[test]
    fn bytes_and_flat_arrays_encode_and_decode_cleanly() {
        let mut heap = RtHeap::new();
        let b_own = heap.alloc_bytes_owned(b"arena-bytes-payload").unwrap();
        let i_raw = heap.alloc_flat_i64(&[10, 20, 30, 40], 4).unwrap();
        let f_raw = heap.alloc_flat_f64(&[1.5, 2.5, 3.5], 3).unwrap();
        let i_own = OwnedWord::heap_word(heap.heap_id(), i_raw);
        let f_own = OwnedWord::heap_word(heap.heap_id(), f_raw);
        let owned = heap.alloc_tuple_owned(&[&b_own, &i_own, &f_own]).unwrap();
        let t_a = OwnedWord::from_scalar(Word::int(1)).unwrap();
        let t_b = OwnedWord::from_scalar(Word::int(2)).unwrap();
        let pair_own = heap.alloc_tuple_owned(&[&t_a, &t_b]).unwrap();
        let pair_ref = pair_own.as_ref(&heap).unwrap();
        for mb in 0usize..=160 {
            let lim = FfiArenaLimits {
                max_bytes: mb,
                ..FfiArenaLimits::DEFAULT
            };
            let _ = encode_dag_arena(&heap, pair_ref, &lim);
        }
        heap.release(pair_own).unwrap();
        let wref = owned.as_ref(&heap).unwrap();
        let zero_lim = FfiArenaLimits {
            max_nodes: 0,
            ..FfiArenaLimits::DEFAULT
        };
        let s_own = OwnedWord::from_scalar(Word::int(1)).unwrap();
        assert!(encode_dag_arena(&heap, s_own.as_ref(&heap).unwrap(), &zero_lim).is_err());
        let tight_lim = FfiArenaLimits {
            max_nodes: 3,
            ..FfiArenaLimits::DEFAULT
        };
        assert!(encode_dag_arena(&heap, wref, &tight_lim).is_err());
        for mb in (32usize..=256).step_by(8) {
            let lim = FfiArenaLimits {
                max_bytes: mb,
                ..FfiArenaLimits::DEFAULT
            };
            let _ = encode_dag_arena(&heap, wref, &lim);
        }
        let arena = encode_dag_arena(&heap, wref, &FfiArenaLimits::DEFAULT).unwrap();
        let decoded =
            decode_dag_arena(&mut heap, arena.as_bytes(), &FfiArenaLimits::DEFAULT).unwrap();
        heap.release(decoded).unwrap();
        heap.release(owned).unwrap();
        heap.release(f_own).unwrap();
        heap.release(i_own).unwrap();
        heap.release(b_own).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}
