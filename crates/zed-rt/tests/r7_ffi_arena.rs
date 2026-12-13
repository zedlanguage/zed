//! Functional, structural-sharing (`2^30` diamond DAG), and adversarial
//! fail-closed corruption tests for `zed_rt::ffi_arena` (`R7-03a/dag-export`).

#![forbid(unsafe_code)]

use zed_rt::ffi_arena::codec::compute_arena_digest;
use zed_rt::ffi_arena::{
    ARENA_HEADER_BYTES, ARENA_MAGIC, ARENA_NODE_BYTES, ARENA_VERSION, ArenaKind, FfiArenaBuf,
    FfiArenaError, FfiArenaLimits, decode_dag_arena, encode_dag_arena,
};
use zed_rt::{ObjTag, OwnedWord, RtHeap};

fn mutate_and_rehash(buf: &FfiArenaBuf, f: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
    let mut bytes = buf.as_bytes().to_vec();
    f(&mut bytes);
    if bytes.len() >= ARENA_HEADER_BYTES {
        let digest = compute_arena_digest(&bytes[0..32], &bytes[ARENA_HEADER_BYTES..]);
        bytes[32..64].copy_from_slice(&digest);
    }
    bytes
}

#[test]
fn roundtrip_all_value_kinds_and_zero_leak() {
    let mut src = RtHeap::new();
    let w_unit = OwnedWord::unit();
    let w_false = OwnedWord::bool(false);
    let w_true = OwnedWord::bool(true);
    let w_int_min = OwnedWord::int(i64::MIN);
    let w_int_pos = OwnedWord::int(42);
    let w_f64_fin = OwnedWord::f64(3.25);
    let w_f64_neg0 = OwnedWord::f64(-0.0);
    let w_f64_nan = OwnedWord::f64(f64::NAN);
    let w_atom = OwnedWord::atom(77);

    let w_str_empty = src.alloc_rope_str_owned("").expect("empty str");
    let w_str_utf8 = src
        .alloc_rope_str_owned("hello \u{1F680} zed\0tail")
        .expect("utf8 str");
    let w_bytes_empty = src.alloc_bytes_owned(&[]).expect("empty bytes");
    let w_bytes = src
        .alloc_bytes_owned(&[0xDE, 0xAD, 0xBE, 0xEF])
        .expect("bytes");
    let w_big_zero = src.alloc_bigint_owned(0, &[]).expect("big zero");
    let w_big_pos = src
        .alloc_bigint_owned(1, &[0xFFFF_FFFF_FFFF_FFFF, 7])
        .expect("big pos");
    let w_big_neg = src.alloc_bigint_owned(-1, &[99, 1]).expect("big neg");
    let w_rng_exc = src.alloc_range_owned(0, 10, 2, false).expect("range exc");
    let w_rng_inc = src.alloc_range_owned(-5, 5, 1, true).expect("range inc");
    let w_rng_open = src.alloc_range_open_owned(100, -3).expect("range open");

    let w_arr = src
        .alloc_array_owned(&[&w_int_pos, &w_str_utf8])
        .expect("array");
    let w_pvec = src
        .alloc_pvec_owned(&[&w_true, &w_bytes, &w_big_neg])
        .expect("pvec");
    let k1 = OwnedWord::int(1);
    let k2 = OwnedWord::int(2);
    let k3 = OwnedWord::int(3);
    let w_pset = src.alloc_pset_owned(&[&k1, &k2, &k3]).expect("pset");
    let w_pmap = src
        .alloc_pmap_owned(&[(&k1, &w_str_empty), (&k2, &w_big_pos)])
        .expect("pmap");
    let w_rec = src
        .alloc_record_owned(&[(10, &w_rng_exc), (20, &w_rng_inc), (30, &w_rng_open)])
        .expect("record");
    let w_ap = src
        .alloc_atom_payload_owned(901, &w_str_utf8)
        .expect("atom payload");

    let root = src
        .alloc_tuple_owned(&[
            &w_unit,
            &w_false,
            &w_true,
            &w_int_min,
            &w_int_pos,
            &w_f64_fin,
            &w_f64_neg0,
            &w_f64_nan,
            &w_atom,
            &w_str_empty,
            &w_str_utf8,
            &w_bytes_empty,
            &w_bytes,
            &w_big_zero,
            &w_big_pos,
            &w_big_neg,
            &w_arr,
            &w_pvec,
            &w_pset,
            &w_pmap,
            &w_rec,
            &w_ap,
        ])
        .expect("root tuple");

    let root_ref = root.as_ref(&src).expect("root ref");
    let limits = FfiArenaLimits::default();
    let buf = encode_dag_arena(&src, root_ref, &limits).expect("encode all kinds");
    assert_eq!(buf.as_bytes().len(), buf.stats().total_bytes);
    assert!(buf.stats().shared_edges >= 4);
    assert_eq!(buf.root_id(), Some(buf.stats().node_count - 1));
    assert_eq!(
        buf.content_hash().as_ref().map(|h| &h[..]),
        Some(&buf.as_bytes()[32..64])
    );

    // Verify trailing NUL terminator is physically present in raw payload for every Str node.
    let payload_off = u64::from_le_bytes(buf.as_bytes()[24..32].try_into().expect("8")) as usize;
    let payload = &buf.as_bytes()[payload_off..];
    let mut saw_str = 0usize;
    for i in 0..buf.stats().node_count {
        let n = buf.node(i).expect("node exists");
        if n.kind == ArenaKind::Str {
            saw_str += 1;
            let end = n.data_a as usize + n.meta as usize;
            assert_eq!(payload[end], 0, "C trailing NUL must follow every Str");
        }
    }
    assert!(saw_str >= 2);
    assert!(buf.node(buf.stats().node_count + 1000).is_err());

    // Decode onto a completely independent RtHeap and compare structurally.
    let mut dst = RtHeap::new();
    let decoded = decode_dag_arena(&mut dst, buf.as_bytes(), &limits).expect("decode all kinds");
    let dref = decoded.as_ref(&dst).expect("decoded ref");
    let ditems = dst.inspect_tuple_items(dref).expect("decoded tuple");
    assert_eq!(ditems.len(), 22);
    assert!(ditems[0].is_unit());
    assert_eq!(ditems[1].as_bool(), Some(false));
    assert_eq!(ditems[2].as_bool(), Some(true));
    assert_eq!(ditems[3].as_int(), Some(i64::MIN));
    assert_eq!(ditems[4].as_int(), Some(42));
    assert_eq!(ditems[5].as_f64(), Some(3.25));
    assert_eq!(ditems[6].payload_bits(), (-0.0f64).to_bits());
    assert!(ditems[7].as_f64().expect("nan").is_nan());
    assert_eq!(ditems[8].as_atom(), Some(77));
    assert_eq!(dst.inspect_rope_to_string(ditems[9]).expect("s0"), "");
    assert_eq!(
        dst.inspect_rope_to_string(ditems[10]).expect("s1"),
        "hello \u{1F680} zed\0tail"
    );
    assert_eq!(
        dst.inspect_bytes(ditems[12]).expect("b1"),
        &[0xDE, 0xAD, 0xBE, 0xEF]
    );
    assert_eq!(dst.inspect_bigint(ditems[13]).expect("z"), (0, &[][..]));
    assert_eq!(
        dst.inspect_bigint(ditems[14]).expect("bp"),
        (1, &[0xFFFF_FFFF_FFFF_FFFF, 7][..])
    );
    assert_eq!(
        dst.inspect_bigint(ditems[15]).expect("bn"),
        (-1, &[99, 1][..])
    );

    // Re-encode from dst and assert byte-for-byte canonical equivalence!
    let reencoded = encode_dag_arena(&dst, dref, &limits).expect("re-encode");
    assert_eq!(reencoded.stats().node_count, buf.stats().node_count);
    assert_eq!(reencoded.into_bytes(), buf.as_bytes());

    for h in [
        root,
        w_str_empty,
        w_str_utf8,
        w_bytes_empty,
        w_bytes,
        w_big_zero,
        w_big_pos,
        w_big_neg,
        w_rng_exc,
        w_rng_inc,
        w_rng_open,
        w_arr,
        w_pvec,
        w_pset,
        w_pmap,
        w_rec,
        w_ap,
    ] {
        src.release(h).expect("release src");
    }
    dst.release(decoded).expect("release dst");
    assert_eq!(src.live_objects(), 0);
    assert_eq!(dst.live_objects(), 0);
}

#[test]
fn deep_diamond_dag_2_pow_30_preserves_sharing_and_o1_free() {
    let mut src = RtHeap::new();
    let mut cur = src
        .alloc_rope_str_owned("shared-heap-leaf-payload")
        .expect("leaf");
    for _ in 0..30 {
        let next = src.alloc_tuple_owned(&[&cur, &cur]).expect("diamond level");
        src.release(cur).expect("release prev");
        cur = next;
    }

    let limits = FfiArenaLimits::DEFAULT;
    let wref = cur.as_ref(&src).expect("cur ref");
    let mut buf = encode_dag_arena(&src, wref, &limits).expect("encode 2^30 diamond");
    assert_eq!(buf.stats().node_count, 31);
    assert_eq!(buf.stats().unique_heap_nodes, 31);
    assert_eq!(buf.stats().shared_edges, 30);
    assert!(
        buf.as_bytes().len() < 2048,
        "2^30 diamond must stay tiny: {} B",
        buf.as_bytes().len()
    );

    // Decode into target heap and prove structural sharing is preserved (only 31 live objects!).
    let mut dst = RtHeap::new();
    let decoded = decode_dag_arena(&mut dst, buf.as_bytes(), &limits).expect("decode 2^30 diamond");
    assert_eq!(dst.live_objects(), 31);
    let dref = decoded.as_ref(&dst).expect("decoded ref");
    let re = encode_dag_arena(&dst, dref, &limits).expect("re-encode diamond");
    assert_eq!(re.as_bytes(), buf.as_bytes());

    // O(1) idempotent arena teardown.
    buf.clear_and_free();
    assert!(buf.as_bytes().is_empty());
    assert_eq!(buf.root_id(), None);
    assert_eq!(buf.content_hash(), None);
    assert_eq!(buf.stats().node_count, 0);
    buf.clear_and_free();
    assert!(buf.as_bytes().is_empty());

    src.release(cur).expect("release src");
    dst.release(decoded).expect("release dst");
    assert_eq!(src.live_objects(), 0);
    assert_eq!(dst.live_objects(), 0);
}

#[test]
fn encode_rejections_limits_and_hashmap_growth() {
    let mut h1 = RtHeap::new();
    let h2 = RtHeap::new();
    let s1 = h1
        .alloc_rope_str_owned("cross-heap-arena-rope")
        .expect("s1");
    let s1_ref = s1.as_ref(&h1).expect("s1 ref");
    assert!(matches!(
        encode_dag_arena(&h2, s1_ref, &FfiArenaLimits::DEFAULT),
        Err(FfiArenaError::Runtime(_))
    ));

    // Closure is unsupported for FFI value serialization.
    let cl = h1.alloc_closure_owned(0x1000, 1, &[]).expect("closure");
    let cl_ref = cl.as_ref(&h1).expect("cl ref");
    assert_eq!(
        encode_dag_arena(&h1, cl_ref, &FfiArenaLimits::DEFAULT),
        Err(FfiArenaError::UnsupportedObjectTag(ObjTag::Closure))
    );

    // Budget limits: max_nodes, max_bytes, max_children_per_node, max_depth.
    let items: Vec<OwnedWord> = (0..8)
        .map(|i| h1.alloc_rope_str_owned(&format!("item-{i}")).expect("s"))
        .collect();
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let tup = h1.alloc_tuple_owned(&refs).expect("tup");
    let tup_ref = tup.as_ref(&h1).expect("tup ref");

    let lim_nodes = FfiArenaLimits {
        max_nodes: 4,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(matches!(
        encode_dag_arena(&h1, tup_ref, &lim_nodes),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_nodes",
            ..
        })
    ));

    let lim_bytes = FfiArenaLimits {
        max_bytes: 120,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(matches!(
        encode_dag_arena(&h1, tup_ref, &lim_bytes),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_bytes",
            ..
        })
    ));

    let lim_children = FfiArenaLimits {
        max_children_per_node: 4,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(matches!(
        encode_dag_arena(&h1, tup_ref, &lim_children),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_children_per_node",
            ..
        })
    ));

    let lim_depth = FfiArenaLimits {
        max_depth: 0,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(matches!(
        encode_dag_arena(&h1, tup_ref, &lim_depth),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_depth",
            ..
        })
    ));

    // Exercise budget checks across BigInt, PMap, Record, and AtomPayload containers.
    let big2 = h1.alloc_bigint_owned(1, &[1, 2]).expect("big2");
    let k1 = OwnedWord::int(1);
    let k2 = OwnedWord::int(2);
    let pm2 = h1.alloc_pmap_owned(&[(&k1, &k2), (&k2, &k1)]).expect("pm2");
    let rc2 = h1.alloc_record_owned(&[(1, &k1), (2, &k2)]).expect("rc2");
    let ap1 = h1.alloc_atom_payload_owned(9, &k1).expect("ap1");
    let lim_c1 = FfiArenaLimits {
        max_children_per_node: 1,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(encode_dag_arena(&h1, big2.as_ref(&h1).expect("r"), &lim_c1).is_err());
    assert!(encode_dag_arena(&h1, pm2.as_ref(&h1).expect("r"), &lim_c1).is_err());
    assert!(encode_dag_arena(&h1, rc2.as_ref(&h1).expect("r"), &lim_c1).is_err());
    let lim_n0 = FfiArenaLimits {
        max_nodes: 0,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(encode_dag_arena(&h1, k1.as_ref(&h1).expect("k1"), &lim_n0).is_err());
    let lim_n1 = FfiArenaLimits {
        max_nodes: 1,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(encode_dag_arena(&h1, ap1.as_ref(&h1).expect("r"), &lim_n1).is_err());
    let lim_b140 = FfiArenaLimits {
        max_bytes: 140,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(encode_dag_arena(&h1, rc2.as_ref(&h1).expect("r"), &lim_b140).is_err());
    assert!(encode_dag_arena(&h1, pm2.as_ref(&h1).expect("r"), &lim_b140).is_err());
    for h in [big2, pm2, rc2, ap1] {
        h1.release(h).expect("rel extra");
    }

    // Wide DAG (> 160 distinct shared nodes) forces U64NodeMap growth + rehash.
    let mut wide_nodes = Vec::with_capacity(160);
    for i in 0..160 {
        wide_nodes.push(
            h1.alloc_rope_str_owned(&format!("wide-dag-heap-node-{i:04}"))
                .expect("wide"),
        );
    }
    let mut wide_refs = Vec::with_capacity(320);
    for n in &wide_nodes {
        wide_refs.push(n);
        wide_refs.push(n);
    }
    let wide_tup = h1.alloc_tuple_owned(&wide_refs).expect("wide tup");
    let wbuf = encode_dag_arena(
        &h1,
        wide_tup.as_ref(&h1).expect("r"),
        &FfiArenaLimits::DEFAULT,
    )
    .expect("wide encode");
    assert_eq!(wbuf.stats().unique_heap_nodes, 161);
    assert_eq!(wbuf.stats().shared_edges, 160);

    for x in wide_nodes {
        h1.release(x).expect("rel wide");
    }
    h1.release(wide_tup).expect("rel wide tup");
    for x in items {
        h1.release(x).expect("rel item");
    }
    h1.release(tup).expect("rel tup");
    h1.release(cl).expect("rel cl");
    h1.release(s1).expect("rel s1");
    assert_eq!(h1.live_objects(), 0);
    assert_eq!(h2.live_objects(), 0);
}

#[test]
fn decode_adversarial_corruption_and_zero_leak() {
    let mut src = RtHeap::new();
    let s0 = src.alloc_rope_str_owned("alpha").expect("s0");
    let b0 = src.alloc_bigint_owned(1, &[5]).expect("b0");
    let r0 = src.alloc_range_owned(0, 4, 1, false).expect("r0");
    let k1 = OwnedWord::int(1);
    let k2 = OwnedWord::int(2);
    let set0 = src.alloc_pset_owned(&[&k1, &k2]).expect("set0");
    let map0 = src
        .alloc_pmap_owned(&[(&k1, &s0), (&k2, &b0)])
        .expect("map0");
    let rec0 = src.alloc_record_owned(&[(1, &k1), (2, &k2)]).expect("rec0");
    let ap0 = src.alloc_atom_payload_owned(7, &k1).expect("ap0");
    let bf = OwnedWord::bool(false);
    let root = src
        .alloc_tuple_owned(&[&s0, &b0, &r0, &set0, &map0, &rec0, &ap0, &bf])
        .expect("root");
    let base_buf = encode_dag_arena(
        &src,
        root.as_ref(&src).expect("r"),
        &FfiArenaLimits::DEFAULT,
    )
    .expect("encode base");
    let mut dst = RtHeap::new();
    let lim = FfiArenaLimits::DEFAULT;

    // 1. Header-level verification rejections.
    assert_eq!(
        decode_dag_arena(&mut dst, &[0u8; 16], &lim).unwrap_err(),
        FfiArenaError::TruncatedBuffer {
            actual: 16,
            needed: ARENA_HEADER_BYTES
        }
    );
    let mut bad_magic = base_buf.as_bytes().to_vec();
    bad_magic[0] = b'X';
    assert_eq!(
        decode_dag_arena(&mut dst, &bad_magic, &lim).unwrap_err(),
        FfiArenaError::InvalidMagic
    );
    let mut bad_ver = base_buf.as_bytes().to_vec();
    bad_ver[8..12].copy_from_slice(&(ARENA_VERSION + 1).to_le_bytes());
    assert_eq!(
        decode_dag_arena(&mut dst, &bad_ver, &lim).unwrap_err(),
        FfiArenaError::UnsupportedVersion(ARENA_VERSION + 1)
    );
    let mut bad_flags = base_buf.as_bytes().to_vec();
    bad_flags[12..16].copy_from_slice(&1u32.to_le_bytes());
    assert_eq!(
        decode_dag_arena(&mut dst, &bad_flags, &lim).unwrap_err(),
        FfiArenaError::InvalidFlags(1)
    );
    let mut zero_nodes = base_buf.as_bytes().to_vec();
    zero_nodes[16..20].copy_from_slice(&0u32.to_le_bytes());
    assert!(matches!(
        decode_dag_arena(&mut dst, &zero_nodes, &lim),
        Err(FfiArenaError::InvalidRoot { .. })
    ));
    let mut bad_root = base_buf.as_bytes().to_vec();
    let nc = u32::from_le_bytes(bad_root[16..20].try_into().expect("4"));
    bad_root[20..24].copy_from_slice(&nc.to_le_bytes());
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad_root, &lim),
        Err(FfiArenaError::InvalidRoot { .. })
    ));
    let mut bad_poff = base_buf.as_bytes().to_vec();
    bad_poff[24..32].copy_from_slice(&10u64.to_le_bytes());
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad_poff, &lim),
        Err(FfiArenaError::InvalidPayloadOffset { .. })
    ));
    let mut flipped = base_buf.as_bytes().to_vec();
    let last = flipped.len() - 1;
    flipped[last] ^= 0x01;
    assert_eq!(
        decode_dag_arena(&mut dst, &flipped, &lim).unwrap_err(),
        FfiArenaError::DigestMismatch
    );

    // 2. Decode limits & structural/payload corruptions — EVERY failure leaves dst.live_objects() == 0!
    let tight_bytes = FfiArenaLimits {
        max_bytes: 64,
        ..lim
    };
    assert!(matches!(
        decode_dag_arena(&mut dst, base_buf.as_bytes(), &tight_bytes),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_bytes",
            ..
        })
    ));
    let tight_nodes = FfiArenaLimits {
        max_nodes: 2,
        ..lim
    };
    assert!(matches!(
        decode_dag_arena(&mut dst, base_buf.as_bytes(), &tight_nodes),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_nodes",
            ..
        })
    ));
    let tight_children = FfiArenaLimits {
        max_children_per_node: 1,
        ..lim
    };
    assert!(matches!(
        decode_dag_arena(&mut dst, base_buf.as_bytes(), &tight_children),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_children_per_node",
            ..
        })
    ));
    assert_eq!(dst.live_objects(), 0);

    let find_kind = |k: ArenaKind| -> usize {
        (0..base_buf.stats().node_count)
            .find(|&i| base_buf.node(i).expect("n").kind == k)
            .expect("kind present") as usize
    };
    let str_idx = find_kind(ArenaKind::Str);
    let big_idx = find_kind(ArenaKind::BigInt);
    let rng_idx = find_kind(ArenaKind::Range);
    let set_idx = find_kind(ArenaKind::PSet);
    let map_idx = find_kind(ArenaKind::PMap);
    let rec_idx = find_kind(ArenaKind::Record);
    let ap_idx = find_kind(ArenaKind::AtomPayload);
    let bool_idx = find_kind(ArenaKind::Bool);
    let tup_idx = find_kind(ArenaKind::Tuple);
    let poff = u64::from_le_bytes(base_buf.as_bytes()[24..32].try_into().expect("8")) as usize;

    // Unknown node kind.
    let bad = mutate_and_rehash(&base_buf, |b| b[ARENA_HEADER_BYTES] = 250);
    assert_eq!(
        decode_dag_arena(&mut dst, &bad, &lim).unwrap_err(),
        FfiArenaError::InvalidNodeKind(250)
    );
    assert_eq!(dst.live_objects(), 0);

    // Non-zero aux & data_b.
    let bad = mutate_and_rehash(&base_buf, |b| {
        b[ARENA_HEADER_BYTES + str_idx * ARENA_NODE_BYTES + 2] = 1;
    });
    assert_eq!(
        decode_dag_arena(&mut dst, &bad, &lim).unwrap_err(),
        FfiArenaError::NonZeroReservedField
    );
    let bad = mutate_and_rehash(&base_buf, |b| {
        b[ARENA_HEADER_BYTES + str_idx * ARENA_NODE_BYTES + 16] = 1;
    });
    assert_eq!(
        decode_dag_arena(&mut dst, &bad, &lim).unwrap_err(),
        FfiArenaError::NonZeroReservedField
    );
    assert_eq!(dst.live_objects(), 0);

    // Invalid bool flags.
    let bad = mutate_and_rehash(&base_buf, |b| {
        b[ARENA_HEADER_BYTES + bool_idx * ARENA_NODE_BYTES + 1] = 2;
    });
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad, &lim),
        Err(FfiArenaError::InvalidNodePayload { .. })
    ));
    assert_eq!(dst.live_objects(), 0);

    // Missing trailing NUL & invalid UTF-8 on Str.
    let str_node = base_buf.node(str_idx as u32).expect("str");
    let str_off = poff + str_node.data_a as usize;
    let bad = mutate_and_rehash(&base_buf, |b| b[str_off + str_node.meta as usize] = b'!');
    assert_eq!(
        decode_dag_arena(&mut dst, &bad, &lim).unwrap_err(),
        FfiArenaError::InvalidUtf8OrNul(str_idx as u32)
    );
    assert_eq!(dst.live_objects(), 0);

    let bad = mutate_and_rehash(&base_buf, |b| b[str_off] = 0xFF);
    assert_eq!(
        decode_dag_arena(&mut dst, &bad, &lim).unwrap_err(),
        FfiArenaError::InvalidUtf8OrNul(str_idx as u32)
    );
    assert_eq!(dst.live_objects(), 0);

    // Payload out of bounds (both end > len and u64::MAX checked_add overflow).
    let bad = mutate_and_rehash(&base_buf, |b| {
        let off_pos = ARENA_HEADER_BYTES + str_idx * ARENA_NODE_BYTES + 8;
        b[off_pos..off_pos + 8].copy_from_slice(&999_999u64.to_le_bytes());
    });
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad, &lim),
        Err(FfiArenaError::PayloadOutOfBounds { .. })
    ));
    let bad = mutate_and_rehash(&base_buf, |b| {
        let off_pos = ARENA_HEADER_BYTES + str_idx * ARENA_NODE_BYTES + 8;
        b[off_pos..off_pos + 8].copy_from_slice(&u64::MAX.to_le_bytes());
    });
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad, &lim),
        Err(FfiArenaError::PayloadOutOfBounds { .. })
    ));
    assert_eq!(dst.live_objects(), 0);

    // BigInt corruptions: bad sign, non-canonical zero, empty nonzero, leading zero limb.
    for &(flag, meta_override, limb_zero) in &[
        (3u8, None, false),
        (0u8, None, false),
        (1u8, Some(0u32), false),
        (1u8, None, true),
    ] {
        let big_node = base_buf.node(big_idx as u32).expect("big");
        let bad = mutate_and_rehash(&base_buf, |b| {
            let base = ARENA_HEADER_BYTES + big_idx * ARENA_NODE_BYTES;
            b[base + 1] = flag;
            if let Some(m) = meta_override {
                b[base + 4..base + 8].copy_from_slice(&m.to_le_bytes());
            }
            if limb_zero {
                let loff = poff + big_node.data_a as usize;
                b[loff..loff + 8].copy_from_slice(&0u64.to_le_bytes());
            }
        });
        assert!(matches!(
            decode_dag_arena(&mut dst, &bad, &lim),
            Err(FfiArenaError::InvalidNodePayload { .. })
        ));
        assert_eq!(dst.live_objects(), 0);
    }

    // Range corruptions: bad meta, unknown flag bit, step == 0.
    let rng_node = base_buf.node(rng_idx as u32).expect("rng");
    let bad = mutate_and_rehash(&base_buf, |b| {
        let base = ARENA_HEADER_BYTES + rng_idx * ARENA_NODE_BYTES;
        b[base + 4..base + 8].copy_from_slice(&16u32.to_le_bytes());
    });
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad, &lim),
        Err(FfiArenaError::InvalidNodePayload { .. })
    ));
    let bad = mutate_and_rehash(&base_buf, |b| {
        let base = ARENA_HEADER_BYTES + rng_idx * ARENA_NODE_BYTES;
        b[base + 1] = 0x80;
    });
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad, &lim),
        Err(FfiArenaError::InvalidNodePayload { .. })
    ));
    let bad = mutate_and_rehash(&base_buf, |b| {
        let base = ARENA_HEADER_BYTES + rng_idx * ARENA_NODE_BYTES;
        b[base + 1] = 0x03; // contradictory OPEN | INCLUSIVE
    });
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad, &lim),
        Err(FfiArenaError::InvalidNodePayload { .. })
    ));
    let bad = mutate_and_rehash(&base_buf, |b| {
        let step_pos = poff + rng_node.data_a as usize + 16;
        b[step_pos..step_pos + 8].copy_from_slice(&0i64.to_le_bytes());
    });
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad, &lim),
        Err(FfiArenaError::InvalidNodePayload { .. })
    ));
    assert_eq!(dst.live_objects(), 0);

    // Cycle / forward-ref rejections on Tuple and AtomPayload (mid-arena -> zero leak!).
    let tup_node = base_buf.node(tup_idx as u32).expect("tup");
    let bad = mutate_and_rehash(&base_buf, |b| {
        let cpos = poff + tup_node.data_a as usize;
        b[cpos..cpos + 4].copy_from_slice(&(tup_idx as u32).to_le_bytes());
    });
    assert_eq!(
        decode_dag_arena(&mut dst, &bad, &lim).unwrap_err(),
        FfiArenaError::CycleOrForwardRef {
            parent_id: tup_idx as u32,
            child_id: tup_idx as u32,
        }
    );
    assert_eq!(dst.live_objects(), 0);

    let bad = mutate_and_rehash(&base_buf, |b| {
        let ap_pos = ARENA_HEADER_BYTES + ap_idx * ARENA_NODE_BYTES + 8;
        b[ap_pos..ap_pos + 8].copy_from_slice(&((ap_idx as u64) + 1).to_le_bytes());
    });
    assert!(matches!(
        decode_dag_arena(&mut dst, &bad, &lim),
        Err(FfiArenaError::CycleOrForwardRef { .. })
    ));
    assert_eq!(dst.live_objects(), 0);

    // Unsorted / duplicate keys in PSet, PMap, and Record.
    let set_node = base_buf.node(set_idx as u32).expect("set");
    let bad = mutate_and_rehash(&base_buf, |b| {
        let p0 = poff + set_node.data_a as usize;
        let c0 = [b[p0], b[p0 + 1], b[p0 + 2], b[p0 + 3]];
        b[p0 + 4..p0 + 8].copy_from_slice(&c0);
    });
    assert_eq!(
        decode_dag_arena(&mut dst, &bad, &lim).unwrap_err(),
        FfiArenaError::UnsortedOrDuplicateKey(set_idx as u32)
    );
    assert_eq!(dst.live_objects(), 0);

    let map_node = base_buf.node(map_idx as u32).expect("map");
    let bad = mutate_and_rehash(&base_buf, |b| {
        let p0 = poff + map_node.data_a as usize;
        let k0 = [b[p0], b[p0 + 1], b[p0 + 2], b[p0 + 3]];
        b[p0 + 8..p0 + 12].copy_from_slice(&k0);
    });
    assert_eq!(
        decode_dag_arena(&mut dst, &bad, &lim).unwrap_err(),
        FfiArenaError::UnsortedOrDuplicateKey(map_idx as u32)
    );
    assert_eq!(dst.live_objects(), 0);

    let rec_node = base_buf.node(rec_idx as u32).expect("rec");
    let bad = mutate_and_rehash(&base_buf, |b| {
        let p0 = poff + rec_node.data_a as usize;
        b[p0 + 8..p0 + 12].copy_from_slice(&1u32.to_le_bytes());
    });
    assert_eq!(
        decode_dag_arena(&mut dst, &bad, &lim).unwrap_err(),
        FfiArenaError::UnsortedOrDuplicateKey(rec_idx as u32)
    );
    assert_eq!(dst.live_objects(), 0);

    for h in [root, s0, b0, r0, set0, map0, rec0, ap0] {
        src.release(h).expect("release src");
    }
    assert_eq!(src.live_objects(), 0);
    assert_eq!(dst.live_objects(), 0);
    assert_eq!(&ARENA_MAGIC, b"ZEDARNA1");
}
