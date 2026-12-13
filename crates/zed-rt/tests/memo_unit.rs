//! Comprehensive unit & specification tests for the BLAKE3 fact-address
//! memoization subsystem (`R5-02b/fact-cache`, `design/05-05 §4`,
//! `design/03-02 §2.2`, `design/03-05 §5.4`).

use std::error::Error;

use zed_rt::{
    ArenaPolicy, CANON_NAN_BITS, CutoffResult, FactAddr, FactDomain, FactHasher, KeyCoordinate,
    MemoArena, MemoCallInput, MemoError, MemoLimits, OwnedWord, RtError, RtHeap, Word,
    builtin_atom, canonical_f64_key_bits,
};

type TestResult = Result<(), Box<dyn Error>>;

fn key_for(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(tag);
    h.finish()
}

#[test]
fn fact_addr_hex_display_ordering_and_error_atoms() -> TestResult {
    let bytes: [u8; 32] = std::array::from_fn(|i| (i as u8).wrapping_mul(17).wrapping_add(3));
    let addr = FactAddr::from_bytes(bytes);
    assert_eq!(addr.as_bytes(), &bytes);
    assert_eq!(
        addr.u64_prefix(),
        u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]
        ])
    );

    let hex = addr.to_hex();
    assert_eq!(hex.len(), 64);
    assert_eq!(FactAddr::from_hex(&hex)?, addr);
    assert_eq!(FactAddr::from_hex(&hex.to_uppercase())?, addr);
    assert_eq!(format!("{addr}"), hex);
    assert_eq!(format!("{addr:?}"), format!("FactAddr({hex})"));
    assert_eq!(FactAddr::default(), FactAddr::ZERO);
    assert!(FactAddr::ZERO < addr);

    assert_eq!(FactAddr::from_hex("abcd"), Err(MemoError::InvalidHex));
    let bad_hi = format!("g{}", &hex[1..]);
    let bad_lo = format!("{}z", &hex[..63]);
    assert_eq!(FactAddr::from_hex(&bad_hi), Err(MemoError::InvalidHex));
    assert_eq!(FactAddr::from_hex(&bad_lo), Err(MemoError::InvalidHex));

    assert_eq!(
        MemoError::BudgetExceeded {
            requested_bytes: 128,
            limit_bytes: 64
        }
        .builtin_atom_id(),
        builtin_atom::OUT_OF_MEMORY
    );
    assert_eq!(
        MemoError::EntryLimitExceeded { limit_entries: 4 }.builtin_atom_id(),
        builtin_atom::OUT_OF_MEMORY
    );
    assert_eq!(
        MemoError::CapacityOverflow.builtin_atom_id(),
        builtin_atom::OUT_OF_MEMORY
    );
    assert_eq!(
        MemoError::ClosureNotHashable.builtin_atom_id(),
        builtin_atom::TYPE_MISMATCH
    );
    assert_eq!(
        MemoError::HeapMismatch.builtin_atom_id(),
        builtin_atom::CONTRACT_MISMATCH
    );
    assert_eq!(
        MemoError::InvalidHex.builtin_atom_id(),
        builtin_atom::INVALID_LIMIT
    );
    assert_eq!(
        MemoError::Heap(RtError::OutOfMemory { bytes: 1 }).builtin_atom_id(),
        builtin_atom::OUT_OF_MEMORY
    );
    assert_eq!(
        MemoError::Heap(RtError::OutOfBounds { index: 2, len: 1 }).builtin_atom_id(),
        builtin_atom::OUT_OF_BOUNDS
    );
    assert_eq!(
        MemoError::Heap(RtError::InvalidUtf8 { offset: 0 }).builtin_atom_id(),
        builtin_atom::INVALID_UTF8
    );
    assert_eq!(
        MemoError::Heap(RtError::NotHeapPtr { tag: 0 }).builtin_atom_id(),
        builtin_atom::TYPE_MISMATCH
    );
    assert_eq!(
        MemoError::Heap(RtError::RefCount { reason: "test" }).builtin_atom_id(),
        builtin_atom::CONTRACT_MISMATCH
    );
    assert_eq!(
        MemoError::Heap(RtError::InvalidRange { reason: "test" }).builtin_atom_id(),
        builtin_atom::INVALID_LIMIT
    );
    Ok(())
}

#[test]
fn hasher_domain_separation_framing_and_zed_hash_parity() -> TestResult {
    // Verify exact byte-for-byte parity with `blake3::Hasher::new_derive_key("zed.domain.value.v1")`
    // and `zed-hash` framing tags (`KIND_STR = 0x0a`, `KIND_U64 = 0x05`).
    let mut fh = FactHasher::new(FactDomain::Value);
    fh.write_str("hello");
    fh.write_u64(42);
    let got = fh.finish();

    let mut raw = blake3::Hasher::new_derive_key("zed.domain.value.v1");
    raw.update(&[0x0a]);
    raw.update(&5u64.to_le_bytes());
    raw.update(b"hello");
    raw.update(&[0x05]);
    raw.update(&42u64.to_le_bytes());
    assert_eq!(got.as_bytes(), raw.finalize().as_bytes());

    // Domain separation across all four FactDomain variants.
    let mut d_val = FactHasher::new(FactDomain::Value);
    d_val.write_u32(7);
    let mut d_fa = FactHasher::new(FactDomain::FactAddr);
    d_fa.write_u32(7);
    let mut d_ctx = FactHasher::new(FactDomain::MemoContext);
    d_ctx.write_u32(7);
    let mut d_c1 = FactHasher::new(FactDomain::Custom("dom.a"));
    d_c1.write_u32(7);
    let mut d_c2 = FactHasher::new(FactDomain::Custom("dom.b"));
    d_c2.write_u32(7);

    let set = [
        d_val.finish(),
        d_fa.finish(),
        d_ctx.finish(),
        d_c1.finish(),
        d_c2.finish(),
    ];
    for i in 0..set.len() {
        for j in (i + 1)..set.len() {
            assert_ne!(set[i], set[j]);
        }
    }

    // Concatenation & zero-padding collision resistance.
    let mut s1 = FactHasher::new(FactDomain::Value);
    s1.write_str("ab");
    s1.write_str("c");
    let mut s2 = FactHasher::new(FactDomain::Value);
    s2.write_str("a");
    s2.write_str("bc");
    assert_ne!(s1.finish(), s2.finish());

    let mut b1 = FactHasher::new(FactDomain::Value);
    b1.write_bytes(b"a");
    let mut b2 = FactHasher::new(FactDomain::Value);
    b2.write_bytes(b"a\0");
    assert_ne!(b1.finish(), b2.finish());

    // Exercise every typed primitive framing helper.
    let mut all = FactHasher::new(FactDomain::Value);
    all.write_tag(3);
    all.write_bool(true);
    all.write_u8(9);
    all.write_u32(100);
    all.write_u64(200);
    all.write_i64(-300);
    all.write_u128(400);
    all.write_i128(-500);
    all.write_f64_canonical(1.5);
    all.write_addr(got);
    assert_ne!(all.finish(), FactAddr::ZERO);
    Ok(())
}

#[test]
fn canonical_float_nan_and_signed_zero_semantics() -> TestResult {
    let qnan = f64::NAN;
    let neg_nan = f64::from_bits(0xfff8_0000_0000_0001);
    let payload_nan = f64::from_bits(0x7ff0_0000_0000_0042);

    assert_eq!(canonical_f64_key_bits(qnan), CANON_NAN_BITS);
    assert_eq!(canonical_f64_key_bits(neg_nan), CANON_NAN_BITS);
    assert_eq!(canonical_f64_key_bits(payload_nan), CANON_NAN_BITS);
    assert_ne!(canonical_f64_key_bits(-0.0), canonical_f64_key_bits(0.0));
    assert_eq!(canonical_f64_key_bits(0.0), 0.0f64.to_bits());
    assert_eq!(canonical_f64_key_bits(-0.0), (-0.0f64).to_bits());

    let heap = RtHeap::new();
    let w_pos_zero = OwnedWord::f64(0.0);
    let w_neg_zero = OwnedWord::f64(-0.0);
    let w_nan1 = OwnedWord::f64(qnan);
    let w_nan2 = OwnedWord::f64(neg_nan);
    let w_inf = OwnedWord::f64(f64::INFINITY);
    let w_ninf = OwnedWord::f64(f64::NEG_INFINITY);

    assert_eq!(
        FactHasher::hash_word(&heap, w_nan1.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, w_nan2.as_ref(&heap)?)?
    );
    assert_ne!(
        FactHasher::hash_word(&heap, w_pos_zero.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, w_neg_zero.as_ref(&heap)?)?
    );
    assert_ne!(
        FactHasher::hash_word(&heap, w_inf.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, w_ninf.as_ref(&heap)?)?
    );
    Ok(())
}

#[test]
fn structural_word_hashing_canonicalization_and_closure_rejection() -> TestResult {
    let mut heap = RtHeap::new();

    // Scalar variants: Unit, Bool, Int, Atom.
    let w_unit = OwnedWord::unit();
    let w_true = OwnedWord::bool(true);
    let w_false = OwnedWord::bool(false);
    let w_zero = OwnedWord::int(0);
    let w_pos = OwnedWord::int(42);
    let w_neg = OwnedWord::int(-42);
    let w_min = OwnedWord::int(i64::MIN);
    let w_atom = OwnedWord::atom(7);

    let d_unit = FactHasher::hash_word(&heap, w_unit.as_ref(&heap)?)?;
    let d_true = FactHasher::hash_word(&heap, w_true.as_ref(&heap)?)?;
    let d_false = FactHasher::hash_word(&heap, w_false.as_ref(&heap)?)?;
    assert_ne!(d_unit, d_false);
    assert_ne!(d_true, d_false);

    // Inline i64 vs BigInt canonical equivalence (including trailing zero limb trim).
    let bi_zero = heap.alloc_bigint_owned(0, &[])?;
    let bi_zero_pad = heap.alloc_bigint_owned(1, &[0, 0])?;
    let bi_pos = heap.alloc_bigint_owned(1, &[42, 0])?;
    let bi_neg = heap.alloc_bigint_owned(-1, &[42])?;
    let bi_min = heap.alloc_bigint_owned(-1, &[i64::MIN.unsigned_abs()])?;
    let bi_huge = heap.alloc_bigint_owned(1, &[7, 0, 1])?;

    assert_eq!(
        FactHasher::hash_word(&heap, w_zero.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, bi_zero.as_ref(&heap)?)?
    );
    assert_eq!(
        FactHasher::hash_word(&heap, w_zero.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, bi_zero_pad.as_ref(&heap)?)?
    );
    assert_eq!(
        FactHasher::hash_word(&heap, w_pos.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, bi_pos.as_ref(&heap)?)?
    );
    assert_eq!(
        FactHasher::hash_word(&heap, w_neg.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, bi_neg.as_ref(&heap)?)?
    );
    assert_eq!(
        FactHasher::hash_word(&heap, w_min.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, bi_min.as_ref(&heap)?)?
    );
    assert_ne!(
        FactHasher::hash_word(&heap, bi_huge.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, bi_pos.as_ref(&heap)?)?
    );

    // RopeLeaf & RopeConcat + BytesSlice.
    let s_leaf = heap.alloc_rope_str_owned("alpha")?;
    let s_big = heap.alloc_rope_str_owned(&"z".repeat(4096))?;
    let b_raw = heap.alloc_bytes_owned(b"alpha")?;
    assert_ne!(
        FactHasher::hash_word(&heap, s_leaf.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, b_raw.as_ref(&heap)?)?
    );
    assert_ne!(
        FactHasher::hash_word(&heap, s_big.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, s_leaf.as_ref(&heap)?)?
    );

    // Range extensional canonicalization: 1..5 == 1..=4, empty ranges unify, open range distinct.
    let r_excl = heap.alloc_range_owned(1, 5, 1, false)?;
    let r_incl = heap.alloc_range_owned(1, 4, 1, true)?;
    let r_empty_a = heap.alloc_range_owned(5, 1, 1, false)?;
    let r_empty_b = heap.alloc_range_owned(9, 2, 1, false)?;
    let r_open = heap.alloc_range_open_owned(1, 1)?;
    assert_eq!(
        FactHasher::hash_word(&heap, r_excl.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, r_incl.as_ref(&heap)?)?
    );
    assert_eq!(
        FactHasher::hash_word(&heap, r_empty_a.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, r_empty_b.as_ref(&heap)?)?
    );
    assert_ne!(
        FactHasher::hash_word(&heap, r_excl.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, r_open.as_ref(&heap)?)?
    );

    // Tuple vs Array vs PVec, Record, PMap vs PSet, AtomPayload vs bare Atom.
    let tup = heap.alloc_tuple_owned(&[&w_pos, &s_leaf])?;
    let arr = heap.alloc_array_owned(&[&w_pos, &s_leaf])?;
    let pvec = heap.alloc_pvec_owned(&[&w_pos, &s_leaf])?;
    assert_eq!(
        FactHasher::hash_word(&heap, arr.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, pvec.as_ref(&heap)?)?
    );
    assert_ne!(
        FactHasher::hash_word(&heap, tup.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, arr.as_ref(&heap)?)?
    );

    let rec = heap.alloc_record_owned(&[(2, &w_neg), (1, &w_pos)])?;
    let rec2 = heap.alloc_record_owned(&[(1, &w_pos), (2, &w_neg)])?;
    assert_eq!(
        FactHasher::hash_word(&heap, rec.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, rec2.as_ref(&heap)?)?
    );

    let pset = heap.alloc_pset_owned(&[&w_pos, &w_neg])?;
    let pmap_self = heap.alloc_pmap_owned(&[(&w_pos, &w_pos), (&w_neg, &w_neg)])?;
    let pmap_other = heap.alloc_pmap_owned(&[(&w_pos, &w_neg), (&w_neg, &w_pos)])?;
    assert_eq!(
        FactHasher::hash_word(&heap, pset.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, pmap_self.as_ref(&heap)?)?
    );
    assert_ne!(
        FactHasher::hash_word(&heap, pset.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, pmap_other.as_ref(&heap)?)?
    );

    let atom_pay = heap.alloc_atom_payload_owned(7, &w_pos)?;
    assert_ne!(
        FactHasher::hash_word(&heap, w_atom.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, atom_pay.as_ref(&heap)?)?
    );

    // Closure rejected at root and nested inside Tuple.
    let clo = heap.alloc_closure_owned(0x1234, 1, &[&w_pos])?;
    let clo_tup = heap.alloc_tuple_owned(&[&w_pos, &clo])?;
    assert_eq!(
        FactHasher::hash_word(&heap, clo.as_ref(&heap)?),
        Err(MemoError::ClosureNotHashable)
    );
    assert_eq!(
        FactHasher::hash_word(&heap, clo_tup.as_ref(&heap)?),
        Err(MemoError::ClosureNotHashable)
    );

    for owned in [
        bi_zero,
        bi_zero_pad,
        bi_pos,
        bi_neg,
        bi_min,
        bi_huge,
        s_leaf,
        s_big,
        b_raw,
        r_excl,
        r_incl,
        r_empty_a,
        r_empty_b,
        r_open,
        tup,
        arr,
        pvec,
        rec,
        rec2,
        pset,
        pmap_self,
        pmap_other,
        atom_pay,
        clo,
        clo_tup,
    ] {
        heap.release(owned)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "constructing raw-Word PamSeq, RopeConcat, and BytesSlice fixtures to verify canonical digest parity"
)]
#[test]
fn canonical_parity_across_pam_seq_rope_concat_and_bytes_slice() -> TestResult {
    let mut heap = RtHeap::new();
    let i1 = OwnedWord::int(10);
    let i2 = OwnedWord::int(20);
    let i3 = OwnedWord::int(30);
    let arr = heap.alloc_array_owned(&[&i1, &i2, &i3])?;
    let flat_str = heap.alloc_rope_str_owned("abcdef")?;
    let flat_bytes = heap.alloc_bytes_owned(b"cd")?;

    // SAFETY: All words are scalars or live objects owned by `heap`; each raw
    // allocation is wrapped into an OwnedWord and released before scope exit.
    unsafe {
        let pam_raw = heap.alloc_pam_seq(&[Word::int(10), Word::int(20), Word::int(30)])?;
        let pam_owned = OwnedWord::from_raw_word(&heap, pam_raw)?;
        assert_eq!(
            FactHasher::hash_word(&heap, arr.as_ref(&heap)?)?,
            FactHasher::hash_word(&heap, pam_owned.as_ref(&heap)?)?
        );

        let r_a = heap.alloc_rope_str("abc")?;
        let r_b = heap.alloc_rope_str("def")?;
        let r_cat = heap.rope_concat(r_a, r_b)?;
        let cat_owned = OwnedWord::from_raw_word(&heap, r_cat)?;
        heap.dec_rc(r_a)?;
        heap.dec_rc(r_b)?;
        assert_eq!(
            FactHasher::hash_word(&heap, flat_str.as_ref(&heap)?)?,
            FactHasher::hash_word(&heap, cat_owned.as_ref(&heap)?)?
        );

        let b_full = heap.alloc_bytes(b"abcdef")?;
        let b_sub = heap.bytes_slice(b_full, 2, 4)?;
        let sub_owned = OwnedWord::from_raw_word(&heap, b_sub)?;
        heap.dec_rc(b_full)?;
        assert_eq!(
            FactHasher::hash_word(&heap, flat_bytes.as_ref(&heap)?)?,
            FactHasher::hash_word(&heap, sub_owned.as_ref(&heap)?)?
        );

        heap.release(pam_owned)?;
        heap.release(cat_owned)?;
        heap.release(sub_owned)?;
    }

    heap.release(arr)?;
    heap.release(flat_str)?;
    heap.release(flat_bytes)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn iterative_merkle_dag_100k_chain_on_256kib_stack_and_64_diamond_dag() -> TestResult {
    // 1. 100,000-deep nested AtomPayload chain on a 256 KiB OS thread stack (O(1) stack).
    let handle =
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| -> Result<(), String> {
                let mut heap = RtHeap::new();
                let mut cur = OwnedWord::int(99);
                for step in 0..100_000u32 {
                    let next = heap
                        .alloc_atom_payload_owned(step & 0xff, &cur)
                        .map_err(|e| e.to_string())?;
                    heap.release(cur).map_err(|e| e.to_string())?;
                    cur = next;
                }
                let digest =
                    FactHasher::hash_word(&heap, cur.as_ref(&heap).map_err(|e| e.to_string())?)
                        .map_err(|e| e.to_string())?;
                assert_ne!(digest, FactAddr::ZERO);
                heap.release(cur).map_err(|e| e.to_string())?;
                assert_eq!(heap.live_objects(), 0);
                Ok(())
            })?;
    handle
        .join()
        .map_err(|_| "256 KiB worker panicked")?
        .map_err(|e| format!("worker failed: {e}"))?;

    // 2. 64-deep binary diamond Tuple DAG (2^64 paths, only 65 distinct heap nodes -> O(V + E)).
    let mut heap = RtHeap::new();
    let mut node = heap.alloc_rope_str_owned("diamond-leaf")?;
    for _ in 0..64 {
        let next = heap.alloc_tuple_owned(&[&node, &node])?;
        heap.release(node)?;
        node = next;
    }
    let d1 = FactHasher::hash_word(&heap, node.as_ref(&heap)?)?;
    let d2 = FactHasher::hash_word(&heap, node.as_ref(&heap)?)?;
    assert_eq!(d1, d2);
    assert_ne!(d1, FactAddr::ZERO);
    heap.release(node)?;

    // 3. Forest of 32 distinct compound Tuple subtrees (exercises PtrDigestTable growth + non-empty misses).
    let mut subtrees = Vec::with_capacity(32);
    for i in 0..32u32 {
        let s = heap.alloc_rope_str_owned(&format!("sub-{i}"))?;
        let t = heap.alloc_tuple_owned(&[&s, &OwnedWord::int(i64::from(i))])?;
        heap.release(s)?;
        subtrees.push(t);
    }
    let refs: Vec<&OwnedWord> = subtrees.iter().collect();
    let forest = heap.alloc_array_owned(&refs)?;
    let d_forest = FactHasher::hash_word(&heap, forest.as_ref(&heap)?)?;
    assert_ne!(d_forest, FactAddr::ZERO);
    heap.release(forest)?;
    for sub in subtrees {
        heap.release(sub)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn context_factoring_call_location_exclusion_and_keypaths() -> TestResult {
    let mut heap = RtHeap::new();
    let fn_addr = key_for(0x55aa);
    let inv_s = heap.alloc_rope_str_owned("graph-v1-heap-invariant")?;
    let ctx1 = FactHasher::factor_context(&heap, fn_addr, &[inv_s.as_ref(&heap)?])?;
    let ctx2 = FactHasher::factor_context(&heap, fn_addr, &[inv_s.as_ref(&heap)?])?;
    assert_eq!(ctx1, ctx2);
    assert_eq!(ctx1.as_bytes(), ctx1.as_addr().as_bytes());

    let arg = OwnedWord::int(7);
    let k_ref = FactHasher::factored_key(&heap, ctx1, &[arg.as_ref(&heap)?])?;
    let k_fast = FactHasher::factored_key_scalars(ctx1, &[Word::int(7)])?;
    assert_eq!(k_ref, k_fast);

    // Reject heap pointer in `factored_key_scalars`.
    assert!(FactHasher::factored_key_scalars(ctx1, &[inv_s.as_raw_word()]).is_err());

    // `MemoCallInput::call_location` is strictly excluded from cache keys.
    let v_args = [arg.as_ref(&heap)?];
    let in_a = MemoCallInput {
        context: ctx1,
        varying_args: &v_args,
        call_location: None,
    };
    let in_b = MemoCallInput {
        context: ctx1,
        varying_args: &v_args,
        call_location: Some("src/main.zed:14:9"),
    };
    let in_c = MemoCallInput {
        context: ctx1,
        varying_args: &v_args,
        call_location: Some("src/other.zed:999:1"),
    };
    let ka = FactHasher::hash_call_input(&heap, &in_a)?;
    let kb = FactHasher::hash_call_input(&heap, &in_b)?;
    let kc = FactHasher::hash_call_input(&heap, &in_c)?;
    assert_eq!(ka, kb);
    assert_eq!(kb, kc);
    assert_eq!(ka, k_ref);

    // KeyCoordinate variants produce distinct, deterministic FactAddresses.
    let nested_wave = [1u64, 2, 3];
    let kp_full = [
        KeyCoordinate::Value(inv_s.as_ref(&heap)?),
        KeyCoordinate::Step(5),
        KeyCoordinate::Wave(10, &nested_wave),
        KeyCoordinate::Field(3),
        KeyCoordinate::TupleIndex(1),
        KeyCoordinate::SeqOrigin(42),
    ];
    let fa1 = FactHasher::fact_address(&heap, fn_addr, &kp_full)?;
    let fa2 = FactHasher::fact_address(&heap, fn_addr, &kp_full)?;
    let fa_diff = FactHasher::fact_address(&heap, fn_addr, &[KeyCoordinate::Step(6)])?;
    assert_eq!(fa1, fa2);
    assert_ne!(fa1, fa_diff);

    // Domain tag separation: empty factored_key / factored_key_scalars never collide with empty fact_address.
    let k_empty_fac = FactHasher::factored_key(&heap, ctx1, &[])?;
    let k_empty_sc = FactHasher::factored_key_scalars(ctx1, &[])?;
    let k_empty_kp = FactHasher::fact_address(&heap, ctx1.as_addr(), &[])?;
    assert_eq!(k_empty_fac, k_empty_sc);
    assert_ne!(k_empty_fac, k_empty_kp);

    heap.release(inv_s)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn memo_arena_lifecycle_resize_cutoff_eviction_and_reclaim() -> TestResult {
    let mut heap = RtHeap::new();
    let mut arena = MemoArena::default();
    assert!(arena.is_empty());
    assert_eq!(arena.len(), 0);
    assert_eq!(arena.capacity(), 0);
    assert_eq!(arena.policy(), ArenaPolicy::Standard);
    assert_eq!(arena.limits(), MemoLimits::unbounded());
    assert!(arena.get_ref(&heap, key_for(1))?.is_none());
    assert!(arena.get_and_touch(&heap, key_for(1), 1)?.is_none());
    assert!(arena.get_retained(&mut heap, key_for(1), 1)?.is_none());
    assert_eq!(arena.evict_older_than(&mut heap, 5)?, 0);

    // Insert 40 entries forcing multiple table resizes (8 -> 16 -> 32 -> 64).
    for i in 0..40u64 {
        let s = heap.alloc_rope_str_owned(&format!("val-{i}"))?;
        let prev = arena
            .insert(&heap, key_for(i), s, i + 1)
            .map_err(|(_, e)| e)?;
        assert!(prev.is_none());
    }
    assert_eq!(arena.len(), 40);
    assert!(arena.capacity() >= 64);
    assert!(arena.stats().resizes >= 3);
    assert_eq!(arena.iter_meta().len(), 40);

    // Replace existing key returns old OwnedWord cleanly.
    let v_new = heap.alloc_rope_str_owned("val-0-replaced")?;
    let old = arena
        .insert(&heap, key_for(0), v_new, 50)
        .map_err(|(_, e)| e)?
        .ok_or("expected replaced value")?;
    heap.release(old)?;

    // `get_ref`, `get_and_touch`, and `get_retained`.
    let (wref, meta) = arena
        .get_ref(&heap, key_for(0))?
        .ok_or("expected key 0 present")?;
    assert_eq!(meta.epoch, 50);
    assert_eq!(heap.inspect_rope_to_string(wref)?, "val-0-replaced");

    let (_, touched) = arena
        .get_and_touch(&heap, key_for(1), 80)?
        .ok_or("expected key 1")?;
    assert_eq!(touched.last_accessed_epoch, 80);

    let (retained, ret_meta) = arena
        .get_retained(&mut heap, key_for(2), 90)?
        .ok_or("expected key 2")?;
    assert_eq!(ret_meta.last_accessed_epoch, 90);
    heap.release(retained)?;

    // `get_or_insert_with`: miss then hit.
    let k_goi = key_for(999);
    let mut ran = 0u32;
    let m1 = arena.get_or_insert_with(&mut heap, k_goi, 100, |h| {
        ran += 1;
        h.alloc_rope_str_owned("computed-once")
            .map_err(MemoError::Heap)
    })?;
    assert_eq!(ran, 1);
    assert_eq!(m1.epoch, 100);
    let (r1, _) = arena.get_ref(&heap, k_goi)?.ok_or("expected k_goi")?;
    assert_eq!(heap.inspect_rope_to_string(r1)?, "computed-once");

    let m2 = arena.get_or_insert_with(&mut heap, k_goi, 105, |_| {
        ran += 1;
        Ok(OwnedWord::int(0))
    })?;
    assert_eq!(ran, 1);
    assert_eq!(m2.last_accessed_epoch, 105);
    let (r2, _) = arena.get_ref(&heap, k_goi)?.ok_or("expected k_goi")?;
    assert_eq!(heap.inspect_rope_to_string(r2)?, "computed-once");

    // Adapton / BSalaC `cutoff_update`: fresh -> unchanged -> changed.
    let k_cut = key_for(777);
    let c1 = heap.alloc_rope_str_owned("stable-val")?;
    let res1 = arena
        .cutoff_update(&mut heap, k_cut, c1, 10)
        .map_err(|(_, e)| e)?;
    let d_stable = match res1 {
        CutoffResult::Updated {
            epoch: 10,
            prev_digest: None,
            new_digest,
        } => new_digest,
        other => return Err(format!("unexpected cutoff result: {other:?}").into()),
    };

    // Distinct heap allocation with identical content triggers early cutoff (`Unchanged`).
    let c2 = heap.alloc_rope_str_owned("stable-val")?;
    let res2 = arena
        .cutoff_update(&mut heap, k_cut, c2, 110)
        .map_err(|(_, e)| e)?;
    assert_eq!(
        res2,
        CutoffResult::Unchanged {
            epoch: 110,
            value_digest: d_stable,
        }
    );

    // Different content updates cache and releases prior value.
    let c3 = heap.alloc_rope_str_owned("mutated-val")?;
    let res3 = arena
        .cutoff_update(&mut heap, k_cut, c3, 120)
        .map_err(|(_, e)| e)?;
    assert!(matches!(
        res3,
        CutoffResult::Updated {
            epoch: 120,
            prev_digest: Some(p),
            new_digest,
        } if p == d_stable && new_digest != d_stable
    ));
    assert_eq!(arena.stats().cutoff_hits, 1);
    assert_eq!(arena.stats().cutoff_updates, 2);

    // Evict with min_epoch = 0 on non-empty arena evicts 0 entries cleanly.
    assert_eq!(arena.evict_older_than(&mut heap, 0)?, 0);
    // Partial eviction leaving ~24 entries exercises index rebuild probing collisions.
    let evicted_early = arena.evict_older_than(&mut heap, 20)?;
    assert!(evicted_early > 0);
    // Evict entries with `last_accessed_epoch < 80` (keeps keys 1, 2, k_goi, k_cut).
    let evicted = arena.evict_older_than(&mut heap, 80)?;
    assert_eq!(evicted + evicted_early, 38);
    assert_eq!(arena.len(), 4);
    assert!(arena.get_ref(&heap, key_for(0))?.is_none());
    assert!(arena.get_ref(&heap, key_for(1))?.is_some());
    assert!(arena.get_ref(&heap, key_for(2))?.is_some());
    assert!(arena.get_ref(&heap, k_goi)?.is_some());
    assert!(arena.get_ref(&heap, k_cut)?.is_some());

    // Evict all remaining entries -> resets heap binding cleanly.
    let evicted_rest = arena.evict_older_than(&mut heap, 200)?;
    assert_eq!(evicted_rest, 4);
    assert!(arena.is_empty());
    assert_eq!(heap.live_objects(), 0);

    // Re-insert and reclaim via single-point `release_all`.
    let v_final = heap.alloc_rope_str_owned("final")?;
    arena
        .insert(&heap, key_for(1), v_final, 1)
        .map_err(|(_, e)| e)?;
    assert_eq!(arena.release_all(&mut heap)?, 1);
    assert!(arena.is_empty());
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn memo_arena_limits_heap_mismatch_closure_and_cryptosafe_wipe() -> TestResult {
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();

    // Entry limit & byte budget enforcement with zero leaked handles.
    let limits = MemoLimits::unbounded().with_max_entries(2);
    let mut arena = MemoArena::with_config(limits, ArenaPolicy::CryptoWipeOnDrop);
    let s1 = heap_a.alloc_rope_str_owned("heap-entry-one-val")?;
    let s2 = heap_a.alloc_rope_str_owned("heap-entry-two-val")?;
    let s3 = heap_a.alloc_rope_str_owned("heap-entry-three-val")?;
    arena
        .insert(&heap_a, key_for(1), s1, 1)
        .map_err(|(_, e)| e)?;
    arena
        .insert(&heap_a, key_for(2), s2, 1)
        .map_err(|(_, e)| e)?;
    match arena.insert(&heap_a, key_for(3), s3, 1) {
        Err((returned, MemoError::EntryLimitExceeded { limit_entries: 2 })) => {
            // `cutoff_update` on a fresh key also fails closed on entry limit returning untouched handle.
            match arena.cutoff_update(&mut heap_a, key_for(3), returned, 2) {
                Err((returned2, MemoError::EntryLimitExceeded { limit_entries: 2 })) => {
                    heap_a.release(returned2)?;
                }
                other => {
                    return Err(format!("expected cutoff EntryLimitExceeded, got {other:?}").into());
                }
            }
        }
        other => return Err(format!("expected EntryLimitExceeded, got {other:?}").into()),
    }

    // `get_or_insert_with` cleans up newly computed heap value when insert fails budget.
    let err = arena.get_or_insert_with(&mut heap_a, key_for(4), 1, |h| {
        h.alloc_rope_str_owned("must-be-released")
            .map_err(MemoError::Heap)
    });
    assert!(matches!(err, Err(MemoError::EntryLimitExceeded { .. })));

    // Cross-heap checks on lookup, insert (heap + scalar), cutoff_update, evict, release_all.
    assert_eq!(
        arena.get_ref(&heap_b, key_for(1)).err(),
        Some(MemoError::HeapMismatch)
    );
    let sb = heap_b.alloc_rope_str_owned("other-heap-rope-payload")?;
    match arena.insert(&heap_b, key_for(9), sb, 1) {
        Err((ret, MemoError::HeapMismatch)) => heap_b.release(ret)?,
        other => return Err(format!("expected HeapMismatch, got {other:?}").into()),
    }
    match arena.insert_with_digest(&heap_b, key_for(10), OwnedWord::int(5), FactAddr::ZERO, 1) {
        Err((_, MemoError::HeapMismatch)) => {}
        other => return Err(format!("expected scalar HeapMismatch, got {other:?}").into()),
    }
    let sb2 = heap_b.alloc_rope_str_owned("other-heap-rope-payload-2")?;
    match arena.cutoff_update(&mut heap_b, key_for(1), sb2, 2) {
        Err((ret, MemoError::HeapMismatch)) => heap_b.release(ret)?,
        other => return Err(format!("expected cutoff HeapMismatch, got {other:?}").into()),
    }
    assert_eq!(
        arena.evict_older_than(&mut heap_b, 99).err(),
        Some(MemoError::HeapMismatch)
    );
    assert_eq!(
        arena.release_all(&mut heap_b).err(),
        Some(MemoError::HeapMismatch)
    );

    // Closure rejected in insert & cutoff_update returning untouched OwnedWord.
    let clo = heap_a.alloc_closure_owned(0x400, 0, &[])?;
    match arena.insert(&heap_a, key_for(5), clo, 1) {
        Err((ret, MemoError::ClosureNotHashable)) => {
            match arena.cutoff_update(&mut heap_a, key_for(5), ret, 2) {
                Err((ret2, MemoError::ClosureNotHashable)) => heap_a.release(ret2)?,
                other => return Err(format!("expected cutoff closure err, got {other:?}").into()),
            }
        }
        other => return Err(format!("expected ClosureNotHashable, got {other:?}").into()),
    }

    // Evict 1 entry under CryptoWipeOnDrop, then release_all remaining non-empty entry under CryptoWipeOnDrop.
    assert_eq!(arena.evict_older_than(&mut heap_a, 1)?, 0);
    let _ = arena.get_and_touch(&heap_a, key_for(2), 5)?;
    assert_eq!(arena.evict_older_than(&mut heap_a, 2)?, 1);
    assert_eq!(arena.release_all(&mut heap_a)?, 1);

    // Byte budget failure + non-panicking CryptoWipeOnDrop teardown.
    let mut byte_capped = MemoArena::with_config(
        MemoLimits::unbounded().with_max_bytes(16),
        ArenaPolicy::CryptoWipeOnDrop,
    );
    assert!(matches!(
        byte_capped.insert(&heap_a, key_for(1), OwnedWord::int(7), 1),
        Err((
            _,
            MemoError::BudgetExceeded {
                limit_bytes: 16,
                ..
            }
        ))
    ));

    // CryptoWipeOnDrop multi-reallocation entries growth, eviction, release_all, and Drop.
    let mut wipe_grow =
        MemoArena::with_config(MemoLimits::unbounded(), ArenaPolicy::CryptoWipeOnDrop);
    for i in 0..32u64 {
        let s = heap_a.alloc_rope_str_owned(&format!("secret-{i}"))?;
        wipe_grow
            .insert(&heap_a, key_for(100 + i), s, i + 1)
            .map_err(|(_, e)| e)?;
    }
    assert_eq!(wipe_grow.evict_older_than(&mut heap_a, 10)?, 9);
    assert_eq!(wipe_grow.release_all(&mut heap_a)?, 23);

    // Failed first insert into empty MemoArena (budget or entry limit) must NOT poison heap_id.
    let mut zero_entries = MemoArena::with_config(
        MemoLimits::unbounded().with_max_entries(0),
        ArenaPolicy::Standard,
    );
    let first_a = heap_a.alloc_rope_str_owned("rejected-first")?;
    match zero_entries.insert(&heap_a, key_for(1), first_a, 1) {
        Err((ret, MemoError::EntryLimitExceeded { limit_entries: 0 })) => heap_a.release(ret)?,
        other => return Err(format!("expected EntryLimitExceeded, got {other:?}").into()),
    }
    assert!(zero_entries.get_ref(&heap_b, key_for(1))?.is_none());
    assert_eq!(zero_entries.evict_older_than(&mut heap_b, 9)?, 0);
    assert_eq!(zero_entries.release_all(&mut heap_b)?, 0);

    let mut tiny_bytes = MemoArena::with_config(
        MemoLimits::unbounded().with_max_bytes(16),
        ArenaPolicy::CryptoWipeOnDrop,
    );
    let first_a2 = heap_a.alloc_rope_str_owned("rejected-bytes")?;
    match tiny_bytes.insert(&heap_a, key_for(1), first_a2, 1) {
        Err((
            ret,
            MemoError::BudgetExceeded {
                limit_bytes: 16, ..
            },
        )) => heap_a.release(ret)?,
        other => return Err(format!("expected BudgetExceeded, got {other:?}").into()),
    }
    assert!(tiny_bytes.get_ref(&heap_b, key_for(1))?.is_none());
    assert_eq!(tiny_bytes.release_all(&mut heap_b)?, 0);

    // Scalar-then-heap replacement commits heap_id properly.
    let mut scalar_first = MemoArena::new();
    scalar_first
        .insert(&heap_a, key_for(7), OwnedWord::int(1), 1)
        .map_err(|(_, e)| e)?;
    let heap_val = heap_a.alloc_rope_str_owned("promoted-heap-slot-val")?;
    let prev_sc = scalar_first
        .insert(&heap_a, key_for(7), heap_val, 2)
        .map_err(|(_, e)| e)?
        .ok_or("expected replaced scalar")?;
    heap_a.release(prev_sc)?;
    assert_eq!(
        scalar_first.get_ref(&heap_b, key_for(7)).err(),
        Some(MemoError::HeapMismatch)
    );
    assert_eq!(scalar_first.release_all(&mut heap_a)?, 1);

    // CryptoWipeOnDrop resize & non-panicking Drop on scalar-populated arena.
    let mut wipe_drop =
        MemoArena::with_config(MemoLimits::unbounded(), ArenaPolicy::CryptoWipeOnDrop);
    for i in 0..12u64 {
        wipe_drop
            .insert(&heap_a, key_for(i), OwnedWord::int(i as i64), 1)
            .map_err(|(_, e)| e)?;
    }
    drop(wipe_drop);

    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);
    Ok(())
}
