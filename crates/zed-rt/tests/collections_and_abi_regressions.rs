//! Runtime hardening regressions covering `Word`, `Range`, DAG `cmp_words`,
//! `PMap`, `PVec`, `Rope`, reference-count saturation, C-ABI entrypoints,
//! bounded stdin reading, and replay logs.

use std::cmp::Ordering;
use std::error::Error;
use std::io::{self, BufReader, Cursor, Read};

use zed_rt::abi::{
    zed_rt_array_len, zed_rt_array_new, zed_rt_ctx_new, zed_rt_ctx_try_free, zed_rt_dec_rc,
    zed_rt_inc_rc_checked, zed_rt_port_stdout_write,
};
use zed_rt::replay::PORT_ERR_REPLAY_MISMATCH;
use zed_rt::{
    MainLimits, MemoryPortHost, ObjTag, PortCaps, PortError, RcHeader, RecordingHost, ReplayEvent,
    ReplayHost, ReplayLog, RtError, RtHeap, RtPortHost, StdPortHost, Word, builtin_atom, tag,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
#[expect(
    unsafe_code,
    reason = "testing raw-Word scalar canonicalization and Range cmp"
)]
fn word_canonicalization_and_range_comparison_regressions() -> TestRes {
    let mut heap = RtHeap::new();
    // SAFETY: All heap words belong exclusively to local `heap`.
    unsafe {
        let sig_nan = Word::from_raw_parts(tag::F64, 0x7ff0_0000_0000_0001);
        assert_eq!(sig_nan, Word::f64(f64::NAN));
        assert_eq!(Word::from_raw_parts(tag::BOOL, 2), Word::bool(true));
        assert_eq!(Word::from_raw_parts(tag::BOOL, 0), Word::bool(false));
        assert_eq!(Word::from_raw_parts(tag::UNIT, 99), Word::unit());
        let null_ptr = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert!(matches!(
            heap.cmp_words(null_ptr, null_ptr),
            Err(RtError::NotHeapPtr { .. })
        ));
        let unk = Word::from_raw_parts(0x7f, 0);
        assert_eq!(heap.cmp_words(unk, Word::int(1))?, Ordering::Greater);

        // Extensional Range comparison in cmp_words / words_eq.
        let r_excl = heap.alloc_range(0, 3, 1, false)?;
        let r_incl = heap.alloc_range(0, 2, 1, true)?;
        let r_sliced = heap.range_slice(r_excl, 0, None)?;
        assert_eq!(heap.cmp_words(r_excl, r_incl)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(r_excl, r_sliced)?, Ordering::Equal);
        let s1 = heap.alloc_range(5, 6, 1, false)?;
        let s2 = heap.alloc_range(5, 10, 7, true)?;
        let s3 = heap.alloc_range(5, 3, -3, true)?;
        assert_eq!(heap.cmp_words(s1, s2)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(s2, s3)?, Ordering::Equal);
        let r_small = heap.alloc_range(0, 5, 1, true)?;
        let r_big = heap.alloc_range(10, 20, 1, false)?;
        let r_open = heap.alloc_range_open(0, 1)?;
        assert_eq!(heap.cmp_words(r_small, r_big)?, Ordering::Less);
        assert_eq!(heap.cmp_words(r_incl, r_open)?, Ordering::Less);
        for w in [r_excl, r_incl, r_sliced, s1, s2, s3, r_small, r_big, r_open] {
            heap.dec_rc(w)?;
        }

        // Exhausted open RangeIter reports remaining() == Some(0).
        let open_max = heap.alloc_range_open(i64::MAX, 1)?;
        let mut it_max = heap.range_iter(open_max)?;
        assert_eq!(it_max.remaining(), None);
        assert_eq!(it_max.next(), Some(i64::MAX));
        assert_eq!(it_max.remaining(), Some(0));
        assert_eq!(it_max.next(), None);
        heap.dec_rc(open_max)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing raw-Word DAG cmp_words and compound keys"
)]
fn dag_cmp_words_and_compound_orderable_keys_regressions() -> TestRes {
    let mut heap = RtHeap::new();
    // SAFETY: All heap words belong exclusively to local `heap`.
    unsafe {
        // Depth-40 independently allocated equal shared DAG tuples compare in O(depth).
        let mut da = heap.alloc_tuple(&[Word::int(1), Word::int(1)])?;
        let mut db = heap.alloc_tuple(&[Word::int(1), Word::int(1)])?;
        for _ in 0..40 {
            let na = heap.alloc_tuple(&[da, da])?;
            let nb = heap.alloc_tuple(&[db, db])?;
            heap.dec_rc(da)?;
            heap.dec_rc(db)?;
            da = na;
            db = nb;
        }
        assert_eq!(heap.cmp_words(da, db)?, Ordering::Equal);
        heap.dec_rc(da)?;
        heap.dec_rc(db)?;

        // Shared persistent chain `[T_1..T_n]` compares cleanly, and a late closure is rejected.
        let mut chain_nodes = Vec::new();
        let mut cur = heap.alloc_tuple(&[Word::int(0), Word::int(0)])?;
        chain_nodes.push(cur);
        for i in 1..64i64 {
            cur = heap.alloc_tuple(&[Word::int(i), cur])?;
            chain_nodes.push(cur);
        }
        let ch_a = heap.alloc_array(&chain_nodes)?;
        let ch_b = heap.alloc_array(&chain_nodes)?;
        assert_eq!(heap.cmp_words(ch_a, ch_b)?, Ordering::Equal);
        let late_cl = heap.alloc_closure(0x2000, 1, &[])?;
        let bad_tip = heap.alloc_tuple(&[late_cl, cur])?;
        let mut bad_nodes = chain_nodes.clone();
        bad_nodes.push(bad_tip);
        let bad_a = heap.alloc_array(&bad_nodes)?;
        let bad_b = heap.alloc_array(&bad_nodes)?;
        assert!(matches!(
            heap.cmp_words(bad_a, bad_b),
            Err(RtError::TagMismatch {
                actual: ObjTag::Closure,
                ..
            })
        ));
        for w in [bad_a, bad_b, bad_tip, late_cl, ch_a, ch_b] {
            heap.dec_rc(w)?;
        }
        for w in chain_nodes {
            heap.dec_rc(w)?;
        }

        // Compound orderable-key DAG with leaf heap children (BigInt/Rope/Bytes/Range/PSet).
        let bi = heap.alloc_bigint(1, &[42])?;
        let rp = heap.alloc_rope_str("hi")?;
        let by = heap.alloc_bytes(b"xy")?;
        let rg = heap.alloc_range(0, 5, 1, false)?;
        let ps = heap.alloc_pset(&[Word::int(1), Word::int(2)])?;
        let inner = heap.alloc_tuple(&[bi, rp, by, rg, ps])?;
        let outer = heap.alloc_tuple(&[inner, inner])?;
        assert_eq!(heap.cmp_words(outer, outer)?, Ordering::Equal);
        for w in [outer, inner, ps, rg, by, rp, bi] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "testing closure key rejection in PMap and PSet")]
fn closure_keys_rejected_in_cmp_pmap_and_pset() -> TestRes {
    let mut heap = RtHeap::new();
    // SAFETY: All heap words belong exclusively to local `heap`.
    unsafe {
        let cl = heap.alloc_closure(0x1000, 1, &[])?;
        let tup_cl = heap.alloc_tuple(&[cl])?;
        let arr_cl = heap.alloc_array(&[cl])?;
        let rec_cl = heap.alloc_record(&[(1, cl)])?;
        let mut vec_items = vec![cl];
        for i in 1..35i64 {
            vec_items.push(Word::int(i));
        }
        let vec_cl = heap.alloc_pvec(&vec_items)?;
        let atom_cl = heap.alloc_atom_payload(42, cl)?;
        let map_val_cl = heap.alloc_pmap(&[
            (Word::int(1), Word::int(10)),
            (Word::int(2), Word::int(20)),
            (Word::int(3), cl),
        ])?;
        let map_left_cl = heap.alloc_pmap(&[
            (Word::int(1), cl),
            (Word::int(2), Word::int(20)),
            (Word::int(3), Word::int(30)),
        ])?;
        let empty_m = heap.alloc_pmap_empty()?;
        let empty_s = heap.alloc_pset_empty()?;
        let bad_keys = [
            cl,
            tup_cl,
            arr_cl,
            rec_cl,
            vec_cl,
            atom_cl,
            map_val_cl,
            map_left_cl,
        ];
        for bad_key in bad_keys {
            assert!(matches!(
                heap.cmp_words(bad_key, bad_key),
                Err(RtError::TagMismatch {
                    actual: ObjTag::Closure,
                    ..
                })
            ));
            assert!(matches!(
                heap.pmap_insert(empty_m, bad_key, Word::int(1)),
                Err(RtError::TagMismatch {
                    actual: ObjTag::Closure,
                    ..
                })
            ));
            assert!(matches!(
                heap.pset_insert(empty_s, bad_key),
                Err(RtError::TagMismatch {
                    actual: ObjTag::Closure,
                    ..
                })
            ));
            assert!(heap.pmap_get(empty_m, bad_key).is_err());
            assert!(heap.pmap_remove(empty_m, bad_key).is_err());
        }
        for w in bad_keys {
            heap.dec_rc(w)?;
        }
        heap.dec_rc(empty_m)?;
        heap.dec_rc(empty_s)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing PMap algebra and PVec slice regressions"
)]
fn pmap_symmetric_algebra_and_pvec_slice_regressions() -> TestRes {
    let mut heap = RtHeap::new();
    // SAFETY: All heap words belong exclusively to local `heap`.
    unsafe {
        let mut small = heap.alloc_pmap_empty()?;
        for k in [0i64, 50, 100, 999] {
            small = heap.pmap_insert(small, Word::int(k), Word::int(k + 1000))?;
        }
        let mut big = heap.alloc_pmap_empty()?;
        for k in 0..256i64 {
            big = heap.pmap_insert(big, Word::int(k), Word::int(k))?;
        }
        let u = heap.pmap_union(small, big)?;
        let inter = heap.pmap_intersect(small, big)?;
        let diff = heap.pmap_diff(small, big)?;
        assert_eq!(heap.pmap_len(u)?, 257);
        assert_eq!(heap.pmap_get(u, Word::int(50))?, Some(Word::int(50)));
        assert_eq!(heap.pmap_len(inter)?, 3);
        assert_eq!(heap.pmap_get(inter, Word::int(50))?, Some(Word::int(1050)));
        assert_eq!(heap.pmap_len(diff)?, 1);
        assert_eq!(heap.pmap_get(diff, Word::int(999))?, Some(Word::int(1999)));
        for w in [u, inter, diff, small, big] {
            heap.dec_rc(w)?;
        }

        // Full-range pvec_slice is 0-alloc; chunked partial slice matches all indices.
        let items: Vec<Word> = (0..1100i64).map(Word::int).collect();
        let pv = heap.alloc_pvec(&items)?;
        let allocs_before = heap.stats().total_allocs;
        let pv_full = heap.pvec_slice(pv, 0, 1100)?;
        assert_eq!(pv_full, pv);
        assert_eq!(heap.stats().total_allocs, allocs_before);
        let pv_aligned = heap.pvec_slice(pv, 32, 1088)?;
        let pv_unaligned = heap.pvec_slice(pv, 5, 1077)?;
        let pv_empty = heap.pvec_slice(pv, 50, 50)?;
        assert_eq!(heap.pvec_to_vec(pv_aligned)?, items[32..1088]);
        assert_eq!(heap.pvec_to_vec(pv_unaligned)?, items[5..1077]);
        assert_eq!(heap.pvec_len(pv_empty)?, 0);
        for w in [pv_full, pv_aligned, pv_unaligned, pv_empty, pv] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "testing Rope DAG overflow and carry-spine OOM")]
fn rope_dag_overflow_and_carry_spine_oom_regressions() -> TestRes {
    let mut heap = RtHeap::new();
    // SAFETY: All heap words belong exclusively to local `heap`, `h`, or `lim_h`.
    unsafe {
        let mut dag = heap.alloc_rope_str(&"X".repeat(1024))?;
        for _ in 0..53 {
            let next = heap.rope_concat(dag, dag)?;
            heap.dec_rc(dag)?;
            dag = next;
        }
        assert_eq!(heap.rope_byte_len(dag)?, 1u64 << 63);
        assert!(matches!(
            heap.rope_to_string(dag),
            Err(RtError::OutOfMemory { .. })
        ));
        heap.dec_rc(dag)?;

        let c1k = heap.alloc_rope_str(&"A".repeat(1024))?;
        let mut carried = heap.alloc_rope_str("")?;
        for _ in 0..37 {
            let next = heap.rope_concat(carried, c1k)?;
            heap.dec_rc(carried)?;
            carried = next;
        }
        assert_eq!(heap.rope_byte_len(carried)?, 37 * 1024);
        let (sl, sr) = heap.rope_split_byte(carried, 12_345)?;
        assert_eq!(heap.rope_byte_len(sl)?, 12_345);
        assert_eq!(heap.rope_byte_len(sr)?, 37 * 1024 - 12_345);
        let prep = heap.rope_concat(c1k, carried)?;
        assert_eq!(heap.rope_byte_len(prep)?, 38 * 1024);
        for w in [prep, sl, sr, carried, c1k] {
            heap.dec_rc(w)?;
        }

        let c1 = heap.alloc_rope_str(&"B".repeat(1024))?;
        let mut five = heap.alloc_rope_str(&"C".repeat(5 * 1024))?;
        for _ in 0..7 {
            let next = heap.rope_concat(five, c1)?;
            heap.dec_rc(five)?;
            five = next;
        }
        let flushed = heap.rope_concat(c1, five)?;
        assert_eq!(heap.rope_byte_len(flushed)?, 13 * 1024);
        for w in [flushed, five, c1] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "testing Rope carry-spine OOM sweep")]
fn rope_carry_spine_oom_sweep_regressions() -> TestRes {
    // SAFETY: All heap words belong exclusively to local `h` or `lim_h`.
    unsafe {
        for extra in 0..12u64 {
            let mut h = RtHeap::new();
            let leaf = h.alloc_rope_str(&"D".repeat(1024))?;
            let mut r = leaf;
            h.inc_rc(r)?;
            for _ in 0..10 {
                let n = h.rope_concat(r, leaf)?;
                h.dec_rc(r)?;
                r = n;
            }
            let base_bytes = h.stats().live_bytes;
            let mut lim_h = RtHeap::with_memory_limit(base_bytes.saturating_sub(384) + extra * 96);
            let l2 = lim_h.alloc_rope_str(&"E".repeat(1024))?;
            let mut r2 = l2;
            lim_h.inc_rc(r2)?;
            for _ in 0..10 {
                if let Ok(n) = lim_h.rope_concat(r2, l2) {
                    lim_h.dec_rc(r2)?;
                    r2 = n;
                }
            }
            if let Ok(joined) = lim_h.rope_concat(l2, r2) {
                lim_h.dec_rc(joined)?;
            }
            lim_h.dec_rc(r2)?;
            lim_h.dec_rc(l2)?;
            assert_eq!(lim_h.live_objects(), 0);
            h.dec_rc(r)?;
            h.dec_rc(leaf)?;
            assert_eq!(h.live_objects(), 0);
        }
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI array/rc/stdout and RC saturation"
)]
fn cabi_array_rc_saturation_and_stdout_oom_regressions() -> TestRes {
    // SAFETY: `ctx` is created by `zed_rt_ctx_new` and freed via `zed_rt_ctx_try_free`.
    unsafe {
        let ctx = zed_rt_ctx_new(64);
        (*ctx).set_ports(Box::new(MemoryPortHost::new(PortCaps::stdio())));
        let arr_items = [Word::int(10), Word::int(20), Word::int(30)];
        let arr = zed_rt_array_new(ctx, arr_items.as_ptr(), arr_items.len());
        assert_eq!(zed_rt_array_len(ctx, arr), 3);
        assert_eq!(zed_rt_array_len(ctx, Word::int(1)), -1);
        assert_eq!(zed_rt_array_len(std::ptr::null(), arr), -1);
        assert_eq!(zed_rt_inc_rc_checked(ctx, arr), Word::unit());
        assert_eq!(zed_rt_inc_rc_checked(ctx, Word::int(1)), Word::unit());
        assert_eq!(
            zed_rt_inc_rc_checked(std::ptr::null_mut(), arr),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        zed_rt_dec_rc(ctx, arr);
        assert_eq!(zed_rt_ctx_try_free(ctx), 1);
        zed_rt_dec_rc(ctx, arr);

        let mut big_r = (*ctx).heap.alloc_rope_str(&"Z".repeat(1024))?;
        for _ in 0..53 {
            let next = (*ctx).heap.rope_concat(big_r, big_r)?;
            (*ctx).heap.dec_rc(big_r)?;
            big_r = next;
        }
        assert_eq!(
            zed_rt_port_stdout_write(ctx, big_r),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        (*ctx).heap.dec_rc(big_r)?;

        // Immortal sentinel (`u64::MAX`) is a no-op; true non-atomic and atomic overflow fail closed.
        let sat = (*ctx).heap.alloc_tuple(&[Word::int(7)])?;
        if sat.is_heap_ptr() {
            let hdr_ptr =
                std::ptr::with_exposed_provenance_mut::<RcHeader>(sat.payload_bits() as usize);
            (*hdr_ptr)
                .refcount
                .store(u64::MAX, std::sync::atomic::Ordering::Relaxed);
            assert_eq!(zed_rt_inc_rc_checked(ctx, sat), Word::unit());
            zed_rt_dec_rc(ctx, sat);
            assert_eq!((*ctx).heap.refcount(sat)?, u64::MAX);
            assert_eq!((*ctx).heap.live_objects(), 1);

            (*hdr_ptr)
                .refcount
                .store(zed_rt::RC_COUNT_MASK, std::sync::atomic::Ordering::Relaxed);
            assert_eq!(
                zed_rt_inc_rc_checked(ctx, sat),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
            (*hdr_ptr).refcount.store(
                zed_rt::RC_ATOMIC_BIT | (zed_rt::RC_COUNT_MASK - 1),
                std::sync::atomic::Ordering::Relaxed,
            );
            assert_eq!(
                zed_rt_inc_rc_checked(ctx, sat),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );

            (*hdr_ptr)
                .refcount
                .store(1, std::sync::atomic::Ordering::Relaxed);
            zed_rt_dec_rc(ctx, sat);
        }
        assert_eq!(zed_rt_ctx_try_free(ctx), 0);
    }
    Ok(())
}

struct FailAfterBytes(usize);

impl Read for FailAfterBytes {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.0 == 0 {
            return Err(io::Error::new(io::ErrorKind::BrokenPipe, "pipe closed"));
        }
        let n = self.0.min(buf.len());
        buf[..n].fill(b'x');
        self.0 -= n;
        Ok(n)
    }
}

struct BudgetWriteHost(PortCaps);

impl RtPortHost for BudgetWriteHost {
    fn caps(&self) -> &PortCaps {
        &self.0
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        Ok(None)
    }
    fn stdout_write(&mut self, _: &[u8]) -> Result<(), PortError> {
        Err(PortError::BudgetExceeded { bytes: 9, limit: 3 })
    }
    fn stderr_write(&mut self, _: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn file_read(&mut self, _: &str) -> Result<Vec<u8>, PortError> {
        Ok(Vec::new())
    }
    fn file_write(&mut self, _: &str, _: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn clock_now(&mut self) -> Result<zed_rt::ClockReading, PortError> {
        Ok(zed_rt::ClockReading {
            wall_ns: 0,
            monotonic_ns: 0,
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        0
    }
}

#[test]
fn stdin_bounded_drain_and_replay_log_regressions() -> TestRes {
    assert!(MainLimits::bytes_from_text("123XYZ").is_err());

    let mut small_buf =
        BufReader::with_capacity(4, Cursor::new(b"0123456789abcdef\nok\n".as_slice()));
    assert!(matches!(
        StdPortHost::read_line_from_bounded(&mut small_buf, Some(4)),
        Err(PortError::BudgetExceeded { limit: 4, .. })
    ));
    assert_eq!(
        StdPortHost::read_line_from_bounded(&mut small_buf, Some(16))?,
        Some("ok".to_owned())
    );
    let mut no_nl = BufReader::with_capacity(4, Cursor::new(b"0123456789abcdef".as_slice()));
    assert!(matches!(
        StdPortHost::read_line_from_bounded(&mut no_nl, Some(4)),
        Err(PortError::BudgetExceeded { limit: 4, .. })
    ));
    assert_eq!(
        StdPortHost::read_line_from_bounded(&mut no_nl, Some(16))?,
        None
    );

    let mut err_drain = BufReader::with_capacity(4, FailAfterBytes(5));
    assert!(matches!(
        StdPortHost::read_line_from_bounded(&mut err_drain, Some(4)),
        Err(PortError::Io { .. })
    ));
    let mut err_immediate = BufReader::with_capacity(4, FailAfterBytes(0));
    assert!(matches!(
        StdPortHost::read_line_from_bounded(&mut err_immediate, Some(16)),
        Err(PortError::Io { .. })
    ));

    let v1_empty = b"ZEDRLOG1\x00\x00\x00\x00\x00\x00\x00\x00";
    assert_eq!(ReplayLog::decode(v1_empty)?, ReplayLog::new());
    let mut plain_log = ReplayLog::new();
    plain_log.push(ReplayEvent::PortError {
        op: "clock.now".to_owned(),
        target: String::new(),
        kind: PORT_ERR_REPLAY_MISMATCH,
        detail: "plain-detail".to_owned(),
    });
    let plain_dec = ReplayLog::decode(&plain_log.encode())?;
    assert_eq!(plain_dec.initial_monotonic_ns(), None);
    let mut rep_p = ReplayHost::new(PortCaps::deny_all().with_clock(true), plain_dec);
    assert!(matches!(
        rep_p.clock_now(),
        Err(PortError::ReplayMismatch { index: 0, detail }) if detail == "plain-detail"
    ));
    rep_p.finish()?;

    let mut bw_rec = RecordingHost::new(BudgetWriteHost(PortCaps::stdio()));
    assert!(bw_rec.stdout_write(b"123456789").is_err());
    let (_, bw_log) = bw_rec.into_parts();
    let mut bw_rep = ReplayHost::new(PortCaps::stdio(), ReplayLog::decode(&bw_log.encode())?);
    assert!(matches!(
        bw_rep.stdout_write(b"123456789"),
        Err(PortError::BudgetExceeded { bytes: 9, limit: 3 })
    ));
    bw_rep.finish()?;
    Ok(())
}
