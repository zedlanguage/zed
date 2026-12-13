//! Whitebox regression tests for [`super::KeyOrderBudget`] and keyed arena
//! decoding (`NEW-P0-1` comparison DoS budget, memoized aliasing, and fail-closed
//! `as_ref`).

#![forbid(unsafe_code)]

use crate::heap::RtHeap;

use super::super::codec::{
    ARENA_HEADER_BYTES, ARENA_MAGIC, ARENA_NODE_BYTES, ARENA_VERSION, ArenaKind, ArenaNode,
    FfiArenaError, FfiArenaLimits, compute_arena_digest,
};
use super::super::decode::decode_dag_arena;
use super::KeyOrderBudget;

fn pack_raw_arena(nodes: &[ArenaNode], payload: &[u8], root_id: u32) -> Vec<u8> {
    let payload_off = ARENA_HEADER_BYTES + nodes.len() * ARENA_NODE_BYTES;
    let mut hdr = Vec::with_capacity(32);
    hdr.extend_from_slice(&ARENA_MAGIC);
    hdr.extend_from_slice(&ARENA_VERSION.to_le_bytes());
    hdr.extend_from_slice(&0u32.to_le_bytes());
    hdr.extend_from_slice(&(nodes.len() as u32).to_le_bytes());
    hdr.extend_from_slice(&root_id.to_le_bytes());
    hdr.extend_from_slice(&(payload_off as u64).to_le_bytes());

    let mut body = Vec::with_capacity(nodes.len() * ARENA_NODE_BYTES + payload.len());
    for n in nodes {
        n.write_le(&mut body);
    }
    body.extend_from_slice(payload);
    let digest = compute_arena_digest(&hdr, &body);

    let mut out = Vec::with_capacity(ARENA_HEADER_BYTES + body.len());
    out.extend_from_slice(&hdr);
    out.extend_from_slice(&digest);
    out.extend_from_slice(&body);
    out
}

#[test]
fn distinct_pair_adversary_hits_max_compare_bytes_budget() {
    let mut payload = Vec::new();
    let mut nodes = Vec::new();
    for i in 0..64u8 {
        let off = payload.len() as u64;
        payload.extend(std::iter::repeat_n(b'a', 4096));
        payload.push(0x30 + i);
        payload.push(0);
        nodes.push(ArenaNode {
            kind: ArenaKind::Str,
            flags: 0,
            aux: 0,
            meta: 4097,
            data_a: off,
            data_b: 0,
        });
    }
    for i in 0..64u32 {
        for j in (i + 1)..64u32 {
            let off = payload.len() as u64;
            payload.extend_from_slice(&i.to_le_bytes());
            payload.extend_from_slice(&j.to_le_bytes());
            nodes.push(ArenaNode {
                kind: ArenaKind::PSet,
                flags: 0,
                aux: 0,
                meta: 2,
                data_a: off,
                data_b: 0,
            });
        }
    }
    let root_off = payload.len() as u64;
    for id in 64..(nodes.len() as u32) {
        payload.extend_from_slice(&id.to_le_bytes());
    }
    let set_cnt = (nodes.len() - 64) as u32;
    let root_id = nodes.len() as u32;
    nodes.push(ArenaNode {
        kind: ArenaKind::PVec,
        flags: 0,
        aux: 0,
        meta: set_cnt,
        data_a: root_off,
        data_b: 0,
    });
    let raw = pack_raw_arena(&nodes, &payload, root_id);
    let limits = FfiArenaLimits {
        max_bytes: 1 << 20,
        ..FfiArenaLimits::DEFAULT
    };
    let mut heap = RtHeap::new();
    let res = decode_dag_arena(&mut heap, &raw, &limits);
    assert!(matches!(
        res,
        Err(FfiArenaError::LimitExceeded {
            kind: "max_compare_bytes",
            ..
        })
    ));
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn aliased_pair_memo_decodes_cleanly_within_budget() {
    let mut payload = Vec::new();
    let off0 = payload.len() as u64;
    payload.extend(std::iter::repeat_n(b'a', 4096));
    payload.push(0);
    let off1 = payload.len() as u64;
    payload.extend(std::iter::repeat_n(b'a', 4096));
    payload.push(b'b');
    payload.push(0);
    let list_off = payload.len() as u64;
    payload.extend_from_slice(&0u32.to_le_bytes());
    payload.extend_from_slice(&1u32.to_le_bytes());

    let mut nodes = vec![
        ArenaNode {
            kind: ArenaKind::Str,
            flags: 0,
            aux: 0,
            meta: 4096,
            data_a: off0,
            data_b: 0,
        },
        ArenaNode {
            kind: ArenaKind::Str,
            flags: 0,
            aux: 0,
            meta: 4097,
            data_a: off1,
            data_b: 0,
        },
    ];
    for _ in 0..4096u32 {
        nodes.push(ArenaNode {
            kind: ArenaKind::PSet,
            flags: 0,
            aux: 0,
            meta: 2,
            data_a: list_off,
            data_b: 0,
        });
    }
    let root_off = payload.len() as u64;
    for id in 2..4098u32 {
        payload.extend_from_slice(&id.to_le_bytes());
    }
    let root_id = nodes.len() as u32;
    nodes.push(ArenaNode {
        kind: ArenaKind::PVec,
        flags: 0,
        aux: 0,
        meta: 4096,
        data_a: root_off,
        data_b: 0,
    });
    let raw = pack_raw_arena(&nodes, &payload, root_id);
    let limits = FfiArenaLimits {
        max_bytes: 1 << 20,
        ..FfiArenaLimits::DEFAULT
    };
    let mut heap = RtHeap::new();
    let root = decode_dag_arena(&mut heap, &raw, &limits);
    assert!(root.is_ok(), "aliased memo decode failed: {root:?}");
    if let Ok(w) = root {
        let _ = heap.release(w);
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn check_less_fails_closed_on_duplicate_and_as_ref_error() -> Result<(), Box<dyn std::error::Error>>
{
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();
    let w0 = heap_a.alloc_rope_str_owned("alpha-heap-owned-key")?;
    let w1 = heap_b.alloc_rope_str_owned("beta-heap-owned-key")?;
    let nodes = [w0, w1];
    let meta = [(0usize, 32u64), (0usize, 32u64)];
    let mut budget = KeyOrderBudget::new(&FfiArenaLimits::DEFAULT);
    assert_eq!(
        budget.check_less(&heap_a, &nodes, &meta, 0, 0, 7),
        Err(FfiArenaError::UnsortedOrDuplicateKey(7))
    );
    assert_eq!(
        budget.check_less(&heap_a, &nodes, &meta, 0, 1, 9),
        Err(FfiArenaError::UnsortedOrDuplicateKey(9))
    );
    let [w0, w1] = nodes;
    let _ = heap_a.release(w0);
    let _ = heap_b.release(w1);
    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);
    Ok(())
}

#[test]
fn doubled_rope_2_to_41_bytes_fails_closed_before_flattening()
-> Result<(), Box<dyn std::error::Error>> {
    use super::super::encode::encode_dag_arena;
    use crate::owned::WordRef;

    let mut heap = RtHeap::new();
    let mut cur = heap.alloc_rope_str("ab")?;
    for _ in 0..40 {
        let next = heap.rope_concat_inner(cur, cur)?;
        heap.release_live(cur);
        cur = next;
    }
    assert_eq!(heap.rope_byte_len_inner(cur), Ok(2u64 << 40));
    let wref = WordRef::from_heap_child(heap.heap_id(), cur);
    let res = encode_dag_arena(&heap, wref, &FfiArenaLimits::DEFAULT);
    assert!(matches!(
        res,
        Err(FfiArenaError::LimitExceeded {
            kind: "max_bytes",
            ..
        })
    ));
    heap.release_live(cur);
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn empty_pmap_and_record_decode_zero_depth() -> Result<(), Box<dyn std::error::Error>> {
    let mut heap = RtHeap::new();
    let limits = FfiArenaLimits::DEFAULT;
    for kind in [ArenaKind::PMap, ArenaKind::Record] {
        let raw = pack_raw_arena(
            &[ArenaNode {
                kind,
                flags: 0,
                aux: 0,
                meta: 0,
                data_a: 0,
                data_b: 0,
            }],
            &[],
            0,
        );
        let w = decode_dag_arena(&mut heap, &raw, &limits)?;
        let _ = heap.release(w);
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn unsorted_record_and_pmap_fail_closed() -> Result<(), Box<dyn std::error::Error>> {
    let mut heap = RtHeap::new();
    let limits = FfiArenaLimits::DEFAULT;
    let mk_int = |v: u64| ArenaNode {
        kind: ArenaKind::Int,
        flags: 0,
        aux: 0,
        meta: 0,
        data_a: v,
        data_b: 0,
    };

    let mut payload = Vec::new();
    for v in [5u32, 0, 5, 0] {
        payload.extend_from_slice(&v.to_le_bytes());
    }
    let rec_node = ArenaNode {
        kind: ArenaKind::Record,
        flags: 0,
        aux: 0,
        meta: 2,
        data_a: 0,
        data_b: 0,
    };
    let raw_bad_rec = pack_raw_arena(&[mk_int(1), rec_node], &payload, 1);
    assert!(matches!(
        decode_dag_arena(&mut heap, &raw_bad_rec, &limits),
        Err(FfiArenaError::UnsortedOrDuplicateKey(1))
    ));

    let mut mp_payload = Vec::new();
    for v in [1u32, 0, 0, 1] {
        mp_payload.extend_from_slice(&v.to_le_bytes());
    }
    let map_node = ArenaNode {
        kind: ArenaKind::PMap,
        flags: 0,
        aux: 0,
        meta: 2,
        data_a: 0,
        data_b: 0,
    };
    let raw_bad_map = pack_raw_arena(&[mk_int(1), mk_int(2), map_node], &mp_payload, 2);
    assert!(matches!(
        decode_dag_arena(&mut heap, &raw_bad_map, &limits),
        Err(FfiArenaError::UnsortedOrDuplicateKey(2))
    ));
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn keyed_nodes_reject_invalid_child_ids_and_truncation() {
    let mut heap = RtHeap::new();
    let limits = FfiArenaLimits::DEFAULT;
    let mk_int = |v: u64| ArenaNode {
        kind: ArenaKind::Int,
        flags: 0,
        aux: 0,
        meta: 0,
        data_a: v,
        data_b: 0,
    };
    let bad_pair = [99u32.to_le_bytes(), 0u32.to_le_bytes()].concat();
    let bad_val_pair = [0u32.to_le_bytes(), 99u32.to_le_bytes()].concat();
    let bad_set = ArenaNode {
        kind: ArenaKind::PSet,
        flags: 0,
        aux: 0,
        meta: 1,
        data_a: 0,
        data_b: 0,
    };
    assert!(
        decode_dag_arena(
            &mut heap,
            &pack_raw_arena(&[bad_set], &bad_pair, 0),
            &limits
        )
        .is_err()
    );
    for pl in [&bad_pair, &bad_val_pair, &bad_pair[..2]] {
        let pm = ArenaNode {
            kind: ArenaKind::PMap,
            flags: 0,
            aux: 0,
            meta: 1,
            data_a: 0,
            data_b: 0,
        };
        assert!(
            decode_dag_arena(&mut heap, &pack_raw_arena(&[mk_int(1), pm], pl, 1), &limits).is_err()
        );
    }
    for pl in [&bad_val_pair, &bad_pair[..2]] {
        let rc = ArenaNode {
            kind: ArenaKind::Record,
            flags: 0,
            aux: 0,
            meta: 1,
            data_a: 0,
            data_b: 0,
        };
        assert!(
            decode_dag_arena(&mut heap, &pack_raw_arena(&[mk_int(1), rc], pl, 1), &limits).is_err()
        );
    }
    assert_eq!(heap.live_objects(), 0);
}
