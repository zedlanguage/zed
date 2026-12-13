//! Exhaustive unit & branch coverage suite for Track 2 `W8` runtime additions:
//! - `word_small.rs`: 0..=14B inline `SmallString`/`SmallBytes` packing, canonicalization, errors
//! - `bytes.rs`: `BytesView` traits, inline/heap promotion & slice demotion, OOM cleanup
//! - `rope.rs`, `rope_balance.rs`, `rope_ops.rs`: `SmallString` <-> `RopeLeaf`/`RopeConcat` interop
//! - `map_fast.rs`, `map_fast_hash.rs`: `ObjTag::FlatMap` (tag 22) Robin-Hood ops, hashing,
//!   unique reuse, shared promotion to `PMap`, canonical sort, OOM rollback, and full `pmap_*` interop
//! - `word_cmp.rs`, `word_cmp_leaf.rs`, `word_cmp_key.rs`: all inline/heap & `FlatMap` comparisons
//! - `memo`, `keypath`, `ffi_arena`, `par_fold`, `cancel_group`, `patch_pmap`, `iter_drop` interop

use std::cmp::Ordering;
use std::error::Error;

use zed_rt::abi::{
    zed_rt_keypath_entries, zed_rt_keypath_shard, zed_rt_keypath_show,
    zed_rt_par_fold_seq_canonical, zed_rt_pmap_patch, zed_rt_rpc_frame_encode,
};
use zed_rt::ffi_arena::{FfiArenaLimits, decode_dag_arena, encode_dag_arena};
use zed_rt::patch::{EditRank, HeapEditOp, HeapKeyedEdit, PatchAtoms, patch_pmap_owned};
use zed_rt::{
    BytesView, FactHasher, ObjTag, OwnedWord, PMapDiffAtoms, PromotedWord, RtContext, RtError,
    RtHeap, SMALL_INLINE_CAP, Word, WordRef, builtin_atom, layout_on_cycle, object_layout,
    par_fold_op, tag,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
#[expect(
    unsafe_code,
    reason = "testing Word::from_raw_parts canonicalization and raw small helpers"
)]
fn word_small_and_bytes_view_exhaustive_coverage() -> TestRes {
    assert_eq!(SMALL_INLINE_CAP, 14);
    assert!(Word::small_str("0123456789abcde").is_none());
    assert!(Word::small_bytes(&[0u8; 15]).is_none());
    assert!(Word::small_str_from_utf8(&[0xFF, 0xFE]).is_none());
    assert!(Word::small_str_from_utf8(b"0123456789abcde").is_none());

    // Exact 0..=14 bytes roundtrip for both SmallString and SmallBytes.
    let raw = b"0123456789abcd";
    for len in 0..=SMALL_INLINE_CAP {
        let s = Word::small_str(std::str::from_utf8(&raw[..len])?).ok_or("small_str")?;
        let b = Word::small_bytes(&raw[..len]).ok_or("small_bytes")?;
        assert!(s.is_small_str() && !s.is_small_bytes() && s.is_valid_scalar() && s.is_scalar());
        assert!(b.is_small_bytes() && !b.is_small_str() && b.is_valid_scalar() && b.is_scalar());
        assert_eq!(s.small_len(), len);
        assert_eq!(b.small_len(), len);
        let (sb, sl) = s.unpack_small_bytes();
        let (bb, bl) = b.unpack_small_bytes();
        assert_eq!(&sb[..sl], &raw[..len]);
        assert_eq!(&bb[..bl], &raw[..len]);
        for (i, &byte) in raw.iter().enumerate().take(len) {
            assert_eq!(s.small_byte_at(i), Some(byte));
            assert_eq!(b.small_byte_at(i), Some(byte));
        }
        assert_eq!(s.small_byte_at(len), None);
        assert_eq!(b.small_byte_at(len), None);
    }
    assert_eq!(Word::int(5).small_byte_at(0), None);
    assert!(!Word::int(5).is_small_str() && !Word::int(5).is_small_bytes());

    // Dirty unused bytes are canonicalized to zero in `from_raw_parts`; invalid len > 14 rejected.
    // SAFETY: Non-heap scalar tags never dereference memory.
    unsafe {
        let dirty_short = Word::from_raw_parts(
            tag::SMALL_STR
                | (2 << 8)
                | (b'a' as u64) << 16
                | (b'b' as u64) << 24
                | (0xFFFF_u64 << 48),
            u64::MAX,
        );
        assert_eq!(dirty_short, Word::small_str("ab").ok_or("ab")?);
        let dirty_long = Word::from_raw_parts(
            Word::small_bytes(b"01234567").ok_or("b8")?.tag(),
            Word::small_bytes(b"01234567").ok_or("b8")?.payload_bits() | (0xFFFF_u64 << 48),
        );
        assert_eq!(dirty_long, Word::small_bytes(b"01234567").ok_or("b8")?);
        let bogus_len = Word::from_raw_parts(tag::SMALL_STR | (20 << 8), 0);
        assert!(!bogus_len.is_small_str());
        assert!(!bogus_len.is_valid_scalar());
        assert_eq!(bogus_len.unpack_small_bytes().1, 0);
    }

    // OwnedWord, WordRef, PromotedWord scalar wrapping for SmallString and SmallBytes.
    let heap = RtHeap::new();
    let ws = Word::small_str("ok").ok_or("ok")?;
    let wb = Word::small_bytes(b"xy").ok_or("xy")?;
    let os = OwnedWord::from_scalar(ws)?;
    let ob = OwnedWord::from_scalar(wb)?;
    assert!(os.is_small_str() && !os.is_small_bytes());
    assert!(ob.is_small_bytes() && !ob.is_small_str());
    let wrs = WordRef::from_scalar(&heap, ws)?;
    let wrb = WordRef::from_scalar(&heap, wb)?;
    assert!(wrs.is_small_str() && !wrs.is_small_bytes());
    assert!(wrb.is_small_bytes() && !wrb.is_small_str());
    assert!(PromotedWord::from_scalar(ws).is_ok());
    assert!(PromotedWord::from_scalar(wb).is_ok());

    // BytesView trait matrix: Borrowed vs Inline, PartialEq, Ord, AsRef, Deref.
    let v_bor = BytesView::Borrowed(b"abc");
    let mut buf = [0u8; SMALL_INLINE_CAP];
    buf[..3].copy_from_slice(b"abc");
    let v_inl = BytesView::Inline { buf, len: 3 };
    assert_eq!(v_bor, v_inl);
    assert_eq!(v_inl.cmp(&v_bor), Ordering::Equal);
    assert_eq!(v_inl.partial_cmp(&v_bor), Some(Ordering::Equal));
    assert_eq!(v_inl.as_ref(), b"abc");
    assert!(v_inl == *b"abc");
    assert!(v_inl == b"abc".as_slice());
    assert!(v_inl == b"abc");
    assert!(v_inl == b"abc".to_vec());
    assert!(v_bor == *b"abc");
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising raw RtHeap rope & bytes inline/heap transitions"
)]
fn rope_and_bytes_inline_heap_boundary_and_oom_coverage() -> TestRes {
    // SAFETY: All raw words belong exclusively to `heap` and are released cleanly.
    unsafe {
        let mut heap = RtHeap::new();

        // Bytes inline ops: slice, slice_or_reuse, concat inline->inline, inline->heap, heap->inline.
        let sb = heap.alloc_bytes(b"abcdef")?;
        assert!(sb.is_small_bytes());
        assert_eq!(heap.bytes_len(sb)?, 6);
        assert_eq!(heap.bytes_get(sb, 2)?, b'c');
        assert!(heap.bytes_get(sb, 6).is_err());
        assert_eq!(heap.bytes_backing_word(sb)?, Word::unit());
        assert!(heap.bytes_slice(sb, 4, 2).is_err());
        assert!(heap.bytes_slice(sb, 0, 9).is_err());
        let sb_sub = heap.bytes_slice(sb, 1, 5)?;
        assert_eq!(heap.bytes_as_slice(sb_sub)?, b"bcde");
        let sb_reuse = heap.bytes_slice_or_reuse(sb_sub, 1, 3)?;
        assert_eq!(heap.bytes_as_slice(sb_reuse)?, b"cd");
        let sb_cat_small = heap.bytes_concat(sb, sb_reuse)?;
        assert!(sb_cat_small.is_small_bytes());
        assert_eq!(heap.bytes_as_slice(sb_cat_small)?, b"abcdefcd");
        let sb_cat_big = heap.bytes_concat(sb_cat_small, sb_cat_small)?;
        assert!(sb_cat_big.is_heap_ptr());
        assert_eq!(heap.bytes_as_slice(sb_cat_big)?, b"abcdefcdabcdefcd");
        // Slicing heap Bytes back into <= 14B returns inline SmallBytes (0 allocs!).
        let a_before = heap.stats().total_allocs;
        let shrunk = heap.bytes_slice(sb_cat_big, 2, 10)?;
        assert!(shrunk.is_small_bytes());
        assert_eq!(heap.stats().total_allocs, a_before);
        assert_eq!(heap.bytes_as_slice(shrunk)?, b"cdefcdab");
        // `bytes_slice_or_reuse` shrinking heap Bytes to <= 14B demotes and releases heap block!
        let demoted = heap.bytes_slice_or_reuse(sb_cat_big, 0, 5)?;
        assert!(demoted.is_small_bytes());
        assert_eq!(heap.bytes_as_slice(demoted)?, b"abcde");
        assert_eq!(heap.live_objects(), 0);

        // Rope inline ops: empty/multi-byte UTF-8, char_at, byte_at, for_each_chunk, split, slice, to_bytes, from_bytes.
        let rs_empty = heap.alloc_rope_str("")?;
        let rs_uni = heap.alloc_rope_str("aé中🚀")?;
        assert!(rs_empty.is_small_str() && rs_uni.is_small_str());
        assert_eq!(heap.rope_height(rs_uni)?, 0);
        assert_eq!(heap.rope_byte_len(rs_uni)?, 10);
        assert_eq!(heap.rope_char_len(rs_uni)?, 4);
        assert_eq!(heap.rope_byte_at(rs_uni, 0)?, b'a');
        assert_eq!(heap.rope_byte_at(rs_uni, 1)?, 0xC3);
        assert!(heap.rope_byte_at(rs_uni, 10).is_err());
        assert_eq!(heap.rope_char_at(rs_uni, 2)?, '中');
        assert_eq!(heap.rope_char_at(rs_uni, 3)?, '🚀');
        assert!(heap.rope_char_at(rs_uni, 4).is_err());
        assert_eq!(heap.rope_char_to_byte_offset(rs_uni, 2)?, 3);
        assert_eq!(heap.rope_char_to_byte_offset(rs_uni, 99)?, 10);
        let mut chunks = Vec::new();
        heap.rope_for_each_chunk(rs_empty, |c| chunks.push(c.to_owned()))?;
        assert!(chunks.is_empty());
        heap.rope_for_each_chunk(rs_uni, |c| chunks.push(c.to_owned()))?;
        assert_eq!(chunks, vec!["aé中🚀"]);

        // Inline split (ok, OOB, mid-UTF8 error) and slice (ok, mid-UTF8 start/end error).
        let (sl, sr) = heap.rope_split_byte(rs_uni, 3)?;
        assert_eq!(heap.rope_to_string(sl)?, "aé");
        assert_eq!(heap.rope_to_string(sr)?, "中🚀");
        assert!(heap.rope_split_byte(rs_uni, 11).is_err());
        assert!(heap.rope_split_byte(rs_uni, 2).is_err());
        assert!(heap.rope_slice_bytes(rs_uni, 2, 3).is_err());
        assert!(heap.rope_slice_bytes(rs_uni, 0, 2).is_err());
        let sl_mid = heap.rope_slice_bytes(rs_uni, 1, 6)?;
        assert_eq!(heap.rope_to_string(sl_mid)?, "é中");

        // Rope <-> Bytes roundtrip on inline and heap sizes + rope_slice_chars full/empty/multi-leaf.
        let as_b = heap.rope_to_bytes(rs_uni)?;
        assert!(as_b.is_small_bytes());
        let back_s = heap.bytes_to_rope(as_b)?;
        assert_eq!(back_s, rs_uni);
        let bad_utf8_b = heap.alloc_bytes(&[0xFF, 0xFE])?;
        assert!(heap.bytes_to_rope(bad_utf8_b).is_err());
        let big_utf8_b = heap.alloc_bytes(b"0123456789abcdef_utf8")?;
        let big_utf8_r = heap.bytes_to_rope(big_utf8_b)?;
        let big_rt_b = heap.rope_to_bytes(big_utf8_r)?;
        assert_eq!(heap.bytes_as_slice(big_rt_b)?, b"0123456789abcdef_utf8");
        let empty_ch = heap.rope_slice_chars(big_utf8_r, 3, 3)?;
        assert_eq!(heap.rope_byte_len(empty_ch)?, 0);
        let full_ch = heap.rope_slice_chars(big_utf8_r, 0, 21)?;
        assert_eq!(heap.rope_to_string(full_ch)?, "0123456789abcdef_utf8");
        for w in [big_utf8_b, big_utf8_r, big_rt_b, full_ch] {
            heap.dec_rc(w)?;
        }

        // Promote SmallString into RopeConcat (small+big, big+small, concat+small carry!).
        let big600 = heap.alloc_rope_str(&"X".repeat(600))?;
        let small_big = heap.rope_concat(rs_uni, big600)?;
        let big_small = heap.rope_concat(big600, rs_uni)?;
        let big_big = heap.rope_concat(big600, big600)?;
        let concat_plus_small = heap.rope_concat(big_big, rs_uni)?;
        assert!(heap.rope_to_string(small_big)?.starts_with("aé中🚀X"));
        assert!(heap.rope_to_string(big_small)?.ends_with("Xaé中🚀"));
        assert!(heap.rope_to_string(concat_plus_small)?.ends_with("Xaé中🚀"));
        // Slicing a huge RopeConcat down to <= 14 bytes returns inline SmallString with 0 allocs!
        let allocs_before = heap.stats().total_allocs;
        let tiny_slice = heap.rope_slice_bytes(small_big, 1, 12)?;
        assert!(tiny_slice.is_small_str());
        assert_eq!(heap.stats().total_allocs, allocs_before);
        assert_eq!(heap.rope_to_string(tiny_slice)?, "é中🚀XX");
        // Splitting `small_big` near the front demotes the <= 14B left half to inline!
        let (sp_l, sp_r) = heap.rope_split_byte(small_big, 10)?;
        assert!(sp_l.is_small_str());
        assert_eq!(sp_l, rs_uni);
        for w in [
            big600,
            small_big,
            big_small,
            big_big,
            concat_plus_small,
            sp_r,
        ] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);

        // OOM during `materialize_small_str_leaf` in `alloc_concat_owned` (both left & right small).
        for limit in [600u64, 650, 700] {
            let mut h = RtHeap::with_memory_limit(limit);
            if let Ok(b600) = h.alloc_rope_str(&"A".repeat(520)) {
                let sm = h.alloc_rope_str("tiny")?;
                if let Ok(c1) = h.rope_concat(sm, b600) {
                    h.dec_rc(c1)?;
                }
                if let Ok(c2) = h.rope_concat(b600, sm) {
                    h.dec_rc(c2)?;
                }
                h.dec_rc(b600)?;
            }
            assert_eq!(h.live_objects(), 0);
        }
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising raw RtHeap FlatMap, word_cmp, and interop APIs"
)]
fn flat_map_full_lifecycle_hashing_cmp_interop_and_oom_coverage() -> TestRes {
    assert!(layout_on_cycle(ObjTag::FlatMap));
    assert_eq!(object_layout(ObjTag::FlatMap, 8)?.size(), 24 + 8 * 40);
    assert!(!format!("{:?}", zed_rt::FlatMapSlot::EMPTY).is_empty());

    // SAFETY: All raw words belong exclusively to each local `RtHeap` / `RtContext`.
    unsafe {
        let mut heap = RtHeap::new();

        // 1. Empty FlatMap + alloc_flat_map(&[]) + TagMismatch + unique growth + duplicate updates (0 allocs!).
        let fm_zero = heap.alloc_flat_map(&[])?;
        assert_eq!(heap.pmap_len(fm_zero)?, 0);
        heap.dec_rc(fm_zero)?;
        let pm_tag_check = heap.alloc_pmap_empty()?;
        assert!(heap.flat_map_to_pmap(pm_tag_check).is_err());
        assert!(heap.flat_map_to_pmap(Word::int(0)).is_err());
        heap.dec_rc(pm_tag_check)?;
        let mut oom_fm = RtHeap::with_memory_limit(0);
        assert!(
            oom_fm
                .alloc_flat_map(&[(Word::int(1), Word::int(2))])
                .is_err()
        );
        let bad_clo = heap.alloc_closure(0x1111, 0, &[])?;
        assert!(
            heap.alloc_flat_map(&[(Word::int(1), Word::int(2)), (bad_clo, Word::int(3))])
                .is_err()
        );
        heap.dec_rc(bad_clo)?;

        let mut fm = heap.alloc_flat_map_empty()?;
        assert_eq!(heap.pmap_len(fm)?, 0);
        assert_eq!(heap.pmap_get(fm, Word::int(1))?, None);
        let (fm_rm_empty, none_rm) = heap.pmap_remove(fm, Word::int(1))?;
        assert_eq!(none_rm, None);
        fm = fm_rm_empty;
        let empty_pm = heap.flat_map_to_pmap(fm)?;
        assert_eq!(heap.pmap_len(empty_pm)?, 0);
        heap.dec_rc(empty_pm)?;

        for i in 0..80i64 {
            fm = heap.pmap_insert(fm, Word::int(i), Word::int(i * 10))?;
        }
        assert_eq!(heap.header(fm)?.tag, ObjTag::FlatMap);
        assert_eq!(heap.pmap_len(fm)?, 80);
        // Unique update of every existing key allocates ZERO bytes!
        let allocs_before = heap.stats().total_allocs;
        for i in 0..80i64 {
            fm = heap.pmap_insert(fm, Word::int(i), Word::int(i * 10 + 1))?;
        }
        assert_eq!(heap.stats().total_allocs, allocs_before);
        for i in 0..80i64 {
            assert_eq!(
                heap.pmap_get(fm, Word::int(i))?,
                Some(Word::int(i * 10 + 1))
            );
            assert!(heap.pmap_contains(fm, Word::int(i))?);
        }
        assert!(!heap.pmap_contains(fm, Word::int(999))?);
        assert_eq!(heap.pmap_kth(fm, 0)?, (Word::int(0), Word::int(1)));
        assert_eq!(heap.pmap_kth(fm, 79)?, (Word::int(79), Word::int(791)));
        assert!(heap.pmap_kth(fm, 80).is_err());

        // Unique Robin-Hood backward-shift delete of odd keys + absent key.
        let (fm_miss, r_miss) = heap.pmap_remove(fm, Word::int(999))?;
        assert_eq!(r_miss, None);
        fm = fm_miss;
        for i in (1..80i64).step_by(2) {
            let (next, removed) = heap.pmap_remove(fm, Word::int(i))?;
            assert_eq!(removed, Some(Word::int(i * 10 + 1)));
            fm = next;
        }
        assert_eq!(heap.pmap_len(fm)?, 40);
        for i in (0..80i64).step_by(2) {
            assert_eq!(
                heap.pmap_get(fm, Word::int(i))?,
                Some(Word::int(i * 10 + 1))
            );
        }

        // Shared `FlatMap` (`rc == 2`) promotes transparently to persistent AVL `PMap` on insert & remove!
        heap.inc_rc(fm)?;
        let shared_ins = heap.pmap_insert(fm, Word::int(100), Word::int(1000))?;
        assert_eq!(heap.header(shared_ins)?.tag, ObjTag::PMap);
        assert_eq!(heap.header(fm)?.tag, ObjTag::FlatMap);
        assert_eq!(heap.pmap_len(fm)?, 40);
        assert_eq!(heap.pmap_len(shared_ins)?, 41);

        heap.inc_rc(fm)?;
        let (shared_rm, rv) = heap.pmap_remove(fm, Word::int(0))?;
        assert_eq!(rv, Some(Word::int(1)));
        assert_eq!(heap.header(shared_rm)?.tag, ObjTag::PMap);
        assert_eq!(heap.pmap_len(fm)?, 40);
        assert_eq!(heap.pmap_len(shared_rm)?, 39);

        // Self-insertion (`fm.set(0, fm)`) triggers shared copy instead of RC cycle!
        let self_ins = heap.pmap_insert(fm, Word::int(999), fm)?;
        assert_eq!(heap.header(self_ins)?.tag, ObjTag::PMap);
        heap.dec_rc(self_ins)?;
        heap.dec_rc(shared_ins)?;
        heap.dec_rc(shared_rm)?;
        assert_eq!(heap.live_objects(), 0);

        // 2. Hash & equality parity across EVERY key carrier in FlatMap (Int/BigInt, SmallStr/Rope, SmallBytes/Bytes, Compound, Closure rejection!).
        let big5 = heap.alloc_bigint(1, &[5])?;
        let big0 = heap.alloc_bigint(0, &[])?;
        let r_long = heap.alloc_rope_str("0123456789abcdef_long")?;
        let r_concat_l = heap.alloc_rope_str(&"L".repeat(600))?;
        let r_concat_r = heap.alloc_rope_str(&"R".repeat(600))?;
        let r_concat = heap.rope_concat(r_concat_l, r_concat_r)?;
        let b_long = heap.alloc_bytes(b"0123456789abcdef_bytes")?;
        let tup = heap.alloc_tuple(&[Word::int(1), Word::small_str("a").ok_or("a")?])?;
        let rec = heap.alloc_record(&[(1, Word::int(2))])?;
        let rng = heap.alloc_range(0, 5, 1, false)?;
        let ivs = heap.alloc_interval_set(&[(1, 3)])?;
        let pset = heap.alloc_pset(&[Word::int(1), Word::int(2)])?;
        let clo = heap.alloc_closure(0x1234, 1, &[])?;
        let small_s = heap.alloc_rope_str("short")?;
        let small_b = heap.alloc_bytes(b"sb")?;

        let poly = heap.alloc_flat_map(&[
            (Word::unit(), Word::int(1)),
            (Word::bool(true), Word::int(2)),
            (Word::int(0), Word::int(3)),
            (Word::int(-7), Word::int(4)),
            (Word::int(5), Word::int(5)),
            (Word::f64(1.5), Word::int(6)),
            (Word::atom(9), Word::int(7)),
            (small_s, Word::int(8)),
            (r_long, Word::int(9)),
            (r_concat, Word::int(10)),
            (small_b, Word::int(11)),
            (b_long, Word::int(12)),
            (tup, Word::int(13)),
            (rec, Word::int(14)),
            (rng, Word::int(15)),
            (ivs, Word::int(16)),
            (pset, Word::int(17)),
        ])?;
        // Lookup `Word::int(5)` via `BigInt(5)`, `Word::int(0)` via `BigInt(0)`!
        assert_eq!(heap.pmap_get(poly, big5)?, Some(Word::int(5)));
        assert_eq!(heap.pmap_get(poly, big0)?, Some(Word::int(3)));
        // Lookup `PSet(1, 2)` via equivalent `FlatMap((1, 1), (2, 2))`!
        let id_fm =
            heap.alloc_flat_map(&[(Word::int(2), Word::int(2)), (Word::int(1), Word::int(1))])?;
        assert_eq!(heap.pmap_get(poly, id_fm)?, Some(Word::int(17)));
        assert_eq!(heap.cmp_words(pset, id_fm)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(id_fm, pset)?, Ordering::Equal);
        // Closure key rejected cleanly!
        assert!(heap.pmap_get(poly, clo).is_err());
        assert!(heap.pmap_insert(poly, clo, Word::int(1)).is_err());
        assert!(heap.pmap_remove(poly, clo).is_err());
        // Closure value inside FlatMap rejected by validate_orderable_key!
        let bad_val_fm = heap.alloc_flat_map(&[(Word::int(1), clo)])?;
        assert!(heap.cmp_words(bad_val_fm, bad_val_fm).is_err());
        heap.dec_rc(bad_val_fm)?;

        // Interop: union, intersect, diff, slice_by_key, struct_diff, patch_pmap_owned on FlatMap!
        let fm_a = heap.alloc_flat_map(&[
            (Word::int(1), Word::int(10)),
            (Word::int(2), Word::int(20)),
            (Word::int(3), Word::int(30)),
        ])?;
        let fm_b = heap.alloc_flat_map(&[
            (Word::int(2), Word::int(200)),
            (Word::int(4), Word::int(400)),
        ])?;
        let pm_b = heap.alloc_pmap(&[
            (Word::int(2), Word::int(200)),
            (Word::int(4), Word::int(400)),
        ])?;
        assert_eq!(heap.cmp_words(fm_b, pm_b)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(pm_b, fm_b)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(fm_a, fm_b)?, Ordering::Less);
        assert_eq!(heap.cmp_words(fm_a, pm_b)?, Ordering::Less);

        let u1 = heap.pmap_union(fm_a, fm_b)?;
        let u2 = heap.pmap_union(fm_a, pm_b)?;
        let inter = heap.pmap_intersect(fm_a, fm_b)?;
        let diff = heap.pmap_diff(fm_a, fm_b)?;
        let sliced = heap.pmap_slice_by_key(fm_a, Word::int(2), Some(Word::int(3)), true)?;
        let sdiff = heap.pmap_struct_diff(
            fm_a,
            fm_b,
            PMapDiffAtoms {
                mode: 0,
                removed: 1,
                changed: 2,
                added: 3,
            },
        )?;
        assert_eq!(heap.cmp_words(u1, u2)?, Ordering::Equal);
        assert_eq!(heap.pmap_len(u1)?, 4);
        assert_eq!(heap.pmap_len(inter)?, 1);
        assert_eq!(heap.pmap_len(diff)?, 2);
        assert_eq!(heap.pmap_len(sliced)?, 2);
        assert_eq!(heap.pmap_len(sdiff)?, 4);

        // word_cmp_leaf: ALL combinations of SmallString/Rope and SmallBytes/Bytes (direct & nested in Tuples).
        let sm_a = Word::small_str("0123456789abcd").ok_or("sm_a")?;
        let sm_z = Word::small_str("zzzz").ok_or("sm_z")?;
        let sm_empty = Word::small_str("").ok_or("sm_empty")?;
        let b_long2 = heap.alloc_bytes(b"0123456789abcdef_bytes2")?;
        let small_b2 = heap.alloc_bytes(b"sc")?;
        assert_eq!(heap.cmp_words(sm_a, r_long)?, Ordering::Less);
        assert_eq!(heap.cmp_words(r_long, sm_a)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(sm_z, r_long)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(r_long, sm_z)?, Ordering::Less);
        assert_eq!(heap.cmp_words(sm_empty, r_long)?, Ordering::Less);
        assert_eq!(heap.cmp_words(r_long, sm_empty)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(sm_a, Word::int(1))?, Ordering::Greater);
        assert_eq!(heap.cmp_words(Word::int(1), sm_a)?, Ordering::Less);
        assert_eq!(heap.cmp_words(small_b, Word::int(1))?, Ordering::Greater);
        assert_eq!(heap.cmp_words(Word::int(1), small_b)?, Ordering::Less);
        assert_eq!(heap.cmp_words(small_s, r_concat)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(r_concat, small_s)?, Ordering::Less);
        assert_eq!(heap.cmp_words(small_b, b_long)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(b_long, small_b)?, Ordering::Less);
        let eq_pairs: [(Word, Word); 8] = [
            (sm_a, sm_z),
            (sm_a, r_long),
            (r_long, sm_a),
            (r_long, r_concat),
            (small_b, small_b2),
            (small_b, b_long),
            (b_long, small_b),
            (b_long, b_long2),
        ];
        for (x, y) in eq_pairs {
            let tx = heap.alloc_tuple(&[Word::int(1), x])?;
            let ty = heap.alloc_tuple(&[Word::int(1), y])?;
            let _ = heap.cmp_words(tx, ty)?;
            heap.dec_rc(tx)?;
            heap.dec_rc(ty)?;
        }
        // Trigger `keys_equal_fast` unequal SmallString & SmallBytes probe path.
        let mut s_fm = heap.alloc_flat_map_empty()?;
        for i in 0..24u8 {
            let k_s = Word::small_str(&format!("k{i:02}")).ok_or("ks")?;
            let k_b = Word::small_bytes(&[b'b', i]).ok_or("kb")?;
            s_fm = heap.pmap_insert(s_fm, k_s, Word::int(i64::from(i)))?;
            s_fm = heap.pmap_insert(s_fm, k_b, Word::int(i64::from(i)))?;
        }
        assert_eq!(
            heap.pmap_get(s_fm, Word::small_str("k99").ok_or("k99")?)?,
            None
        );
        assert_eq!(
            heap.pmap_get(s_fm, Word::small_bytes(&[b'b', 99]).ok_or("b99")?)?,
            None
        );
        heap.dec_rc(s_fm)?;
        heap.dec_rc(b_long2)?;
        let t_sm = heap.alloc_tuple(&[sm_a, small_b])?;
        let t_hp = heap.alloc_tuple(&[r_long, b_long])?;
        assert_eq!(heap.cmp_words(t_sm, t_hp)?, Ordering::Less);
        assert_eq!(heap.cmp_words(t_hp, t_sm)?, Ordering::Greater);

        // Multi-chunk `cmp_ropes` & `cmp_slice_vs_rope` prefix/equal/greater/empty + Small vs heap non-str/non-bytes.
        assert_eq!(heap.cmp_words(sm_a, tup)?, Ordering::Less);
        assert_eq!(heap.cmp_words(tup, sm_a)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(small_b, tup)?, Ordering::Less);
        assert_eq!(heap.cmp_words(tup, small_b)?, Ordering::Greater);
        let r_long2 = heap.alloc_rope_str("0123456789abcdef_long2")?;
        assert_eq!(heap.cmp_words(r_long, r_long2)?, Ordering::Less);
        assert_eq!(heap.cmp_words(r_long2, r_long)?, Ordering::Greater);
        heap.dec_rc(r_long2)?;
        let rc_l = heap.alloc_rope_str(&"A".repeat(600))?;
        let rc_r = heap.alloc_rope_str(&"B".repeat(600))?;
        let rc_ab = heap.rope_concat(rc_l, rc_r)?;
        let rc_ab2 = heap.rope_concat(rc_l, rc_r)?;
        let rc_aa = heap.rope_concat(rc_l, rc_l)?;
        // Split near the join boundary (598..620) creates a 2-byte "AA" left leaf + 20-byte "BB..." right leaf!
        let rc_boundary = heap.rope_slice_bytes(rc_ab, 598, 620)?;
        let sm_aabb = Word::small_str("AABBB").ok_or("sm_aabb")?;
        let sm_aa_only = Word::small_str("AA").ok_or("sm_aa")?;
        assert_eq!(heap.cmp_words(sm_aabb, rc_boundary)?, Ordering::Less);
        assert_eq!(heap.cmp_words(rc_boundary, sm_aabb)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(sm_aa_only, rc_boundary)?, Ordering::Less);
        assert_eq!(heap.cmp_words(rc_ab, rc_ab2)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(rc_aa, rc_ab)?, Ordering::Less);
        assert_eq!(heap.cmp_words(rc_ab, rc_aa)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(rc_l, rc_ab)?, Ordering::Less);
        assert_eq!(heap.cmp_words(rc_ab, rc_l)?, Ordering::Greater);
        let sm_aaa = Word::small_str("AAAA").ok_or("sm_aaa")?;
        let sm_aab = Word::small_str("AAAB").ok_or("sm_aab")?;
        assert_eq!(heap.cmp_words(sm_aaa, rc_ab)?, Ordering::Less);
        assert_eq!(heap.cmp_words(rc_ab, sm_aaa)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(sm_aab, rc_ab)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(rc_ab, sm_aab)?, Ordering::Less);
        for w in [rc_l, rc_r, rc_ab, rc_ab2, rc_aa, rc_boundary] {
            heap.dec_rc(w)?;
        }

        // `patch_pmap_owned` on a `FlatMap`!
        type MapUpdFn = fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>;
        let k2 = OwnedWord::int(2);
        let v99 = OwnedWord::int(99);
        let fm_ow = heap.alloc_flat_map_owned(&[(&OwnedWord::int(1), &OwnedWord::int(10))])?;
        let edits: [HeapKeyedEdit<'_, MapUpdFn>; 1] = [HeapKeyedEdit {
            key: &k2,
            rank: EditRank(0),
            op: HeapEditOp::Insert(&v99),
        }];
        let patched = patch_pmap_owned(&mut heap, &fm_ow, &edits, PatchAtoms::canonical())?;
        assert_eq!(heap.inspect_pmap_entries(patched.as_ref(&heap)?)?.len(), 2);
        heap.release(fm_ow).map_err(|e| e.error)?;
        heap.release(patched).map_err(|e| e.error)?;

        // FFI arena roundtrip with SmallString, SmallBytes, and FlatMap!
        let fm_arena = heap.alloc_flat_map_owned(&[
            (
                &OwnedWord::from_scalar(small_s)?,
                &OwnedWord::from_scalar(small_b)?,
            ),
            (&OwnedWord::int(7), &OwnedWord::int(77)),
        ])?;
        let buf = encode_dag_arena(&heap, fm_arena.as_ref(&heap)?, &FfiArenaLimits::DEFAULT)?;
        let mut dst = RtHeap::new();
        let dec = decode_dag_arena(&mut dst, buf.as_bytes(), &FfiArenaLimits::DEFAULT)?;
        assert_eq!(dst.inspect_pmap_entries(dec.as_ref(&dst)?)?.len(), 2);
        heap.release(fm_arena).map_err(|e| e.error)?;
        dst.release(dec).map_err(|e| e.error)?;
        assert_eq!(dst.live_objects(), 0);

        for w in [
            poly, id_fm, fm_a, fm_b, pm_b, u1, u2, inter, diff, sliced, sdiff, t_sm, t_hp, big5,
            big0, r_long, r_concat_l, r_concat_r, r_concat, b_long, tup, rec, rng, ivs, pset, clo,
        ] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);

        // 3. C-ABI interop on RtContext: keypath, par_fold, pmap_patch, rpc_frame_encode, FactHasher.
        let mut ctx = RtContext::default();
        let cp = &raw mut ctx;
        let fm_c = ctx
            .heap
            .alloc_flat_map(&[(Word::int(1), Word::int(10)), (Word::int(2), Word::int(20))])?;
        let nested_fm = ctx.heap.alloc_flat_map(&[(Word::int(1), fm_c)])?;
        let show_args = [
            Word::unit(),
            fm_c,
            Word::small_str("ks").ok_or("ks")?,
            Word::small_bytes(b"kb").ok_or("kb")?,
        ];
        let shown = zed_rt_keypath_show(cp, show_args.as_ptr(), show_args.len());
        let kp_tup = ctx.heap.alloc_tuple(&[
            Word::small_str("ks").ok_or("ks")?,
            Word::small_bytes(b"kb").ok_or("kb")?,
            fm_c,
        ])?;
        let i3 = Word::int(3);
        let i8 = Word::int(8);
        let sharded = zed_rt_keypath_shard(
            cp,
            kp_tup.tag(),
            kp_tup.payload_bits(),
            i3.tag(),
            i3.payload_bits(),
            i8.tag(),
            i8.payload_bits(),
        );
        let ents = zed_rt_keypath_entries(
            cp,
            builtin_atom::INVALID_LIMIT,
            nested_fm.tag(),
            nested_fm.payload_bits(),
        );
        let folded = zed_rt_par_fold_seq_canonical(
            cp,
            fm_c,
            par_fold_op::ADD,
            0,
            builtin_atom::EMPTY,
            builtin_atom::TYPE_MISMATCH,
        );
        assert_eq!(folded, Word::int(30));
        let empty_delta = ctx.heap.alloc_flat_map_empty()?;
        let patched_c = zed_rt_pmap_patch(cp, fm_c, empty_delta, 0, std::ptr::null());
        assert_eq!(ctx.heap.pmap_len(patched_c)?, 2);
        let dig = ctx.heap.alloc_bytes(&[0xAB; 32])?;
        let route = ctx.heap.alloc_rope_str("svc.ping")?;
        let pay = ctx.heap.alloc_bytes(b"hi")?;
        let enc = zed_rt_rpc_frame_encode(
            cp,
            1,
            1,
            dig.tag(),
            dig.payload_bits(),
            route.tag(),
            route.payload_bits(),
            pay.tag(),
            pay.payload_bits(),
        );
        assert!(enc.is_heap_ptr());
        let h_sm_s = FactHasher::hash_word(&ctx.heap, WordRef::from_scalar(&ctx.heap, route)?)?;
        let h_sm_b = FactHasher::hash_word(&ctx.heap, WordRef::from_scalar(&ctx.heap, pay)?)?;
        assert_ne!(h_sm_s, h_sm_b);
        for w in [
            fm_c,
            nested_fm,
            kp_tup,
            shown,
            sharded,
            ents,
            empty_delta,
            patched_c,
            dig,
            enc,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);

        // 4. OOM sweeps on FlatMap alloc, grow, shared-insert, and flat_map_to_pmap (zero leaks!).
        for limit in [0u64, 24, 64, 200, 344, 512, 900, 1400] {
            let mut h = RtHeap::with_memory_limit(limit);
            if let Ok(mut m) = h.alloc_flat_map_empty() {
                for k in 0..20i64 {
                    match h.pmap_insert(m, Word::int(k), Word::int(k)) {
                        Ok(next) => m = next,
                        Err(_) => break,
                    }
                }
                if h.inc_rc(m).is_ok() {
                    if let Ok(sh) = h.pmap_insert(m, Word::int(99), Word::int(99)) {
                        h.dec_rc(sh)?;
                    } else {
                        h.dec_rc(m)?;
                    }
                }
                h.dec_rc(m)?;
            }
            assert_eq!(h.live_objects(), 0, "FlatMap OOM leak at limit={limit}");
        }
    }
    Ok(())
}
