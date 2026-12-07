//! Deep edge-case, `WB(3, 2)` rotation, key-hashing, structural `diff`, and OOM
//! zero-leak coverage tests for `PamSeq` and `pmap_struct_diff` in `zed-rt`.

use std::cmp::Ordering;
use std::error::Error;

use zed_rt::{PMapDiffAtoms, RtError, RtHeap, Word};

type TestRes = Result<(), Box<dyn Error>>;

const DIFF_ATOMS_SYM: PMapDiffAtoms = PMapDiffAtoms {
    mode: 0,
    removed: 10,
    changed: 11,
    added: 12,
};

fn int_words(lo: i64, hi: i64) -> Vec<Word> {
    (lo..hi).map(Word::int).collect()
}

#[expect(
    unsafe_code,
    reason = "testing raw-Word PamSeq balancing and operations"
)]
#[test]
fn pam_seq_rotations_slice_get_cmp_and_range_sum_edges() -> TestRes {
    let mut heap = RtHeap::new();

    // SAFETY: All words are scalars or live objects owned by `heap`.
    unsafe {
        let empty = heap.alloc_pam_seq(&[])?;
        let base = heap.alloc_pam_seq(&int_words(0, 16))?;
        let c_lr = heap.pam_seq_concat(empty, base)?;
        let c_rl = heap.pam_seq_concat(base, empty)?;
        assert_eq!(heap.pam_seq_to_vec(c_lr)?, int_words(0, 16));
        assert_eq!(heap.pam_seq_to_vec(c_rl)?, int_words(0, 16));
        assert_eq!(heap.cmp_words(c_lr, c_rl)?, Ordering::Equal);

        let full_slice = heap.pam_seq_slice(base, 0, 16)?;
        let empty_slice = heap.pam_seq_slice(base, 8, 4)?;
        assert_eq!(heap.pam_seq_len(full_slice)?, 16);
        assert_eq!(heap.pam_seq_len(empty_slice)?, 0);
        assert!(matches!(
            heap.pam_seq_get(base, 16),
            Err(RtError::OutOfBounds { index: 16, len: 16 })
        ));
        assert_eq!(heap.pam_seq_get(base, 0)?, Word::int(0));
        assert_eq!(heap.pam_seq_get(base, 15)?, Word::int(15));

        // Use PamSeq as a PMap key to hit `pam_seq_len_ptr` and `word_cmp_key` traversal.
        let short_seq = heap.alloc_pam_seq(&int_words(0, 3))?;
        assert_eq!(heap.cmp_words(short_seq, base)?, Ordering::Less);
        assert_eq!(heap.cmp_words(base, short_seq)?, Ordering::Greater);
        let pmap_with_seq_keys =
            heap.alloc_pmap(&[(short_seq, Word::int(1)), (base, Word::int(2))])?;
        assert_eq!(
            heap.pmap_get(pmap_with_seq_keys, short_seq)?,
            Some(Word::int(1))
        );
        assert_eq!(heap.pmap_get(pmap_with_seq_keys, base)?, Some(Word::int(2)));

        // Range sum edge cases: empty range, non-int element, i64 overflow in subtree & accumulator.
        assert_eq!(heap.pam_seq_range_sum_i64(base, 5, 5)?, Some(0));
        assert_eq!(heap.pam_seq_range_sum_i64(empty, 0, 0)?, Some(0));
        assert_eq!(
            heap.pam_seq_range_sum_i64(base, 3, 12)?,
            Some((3..12).sum())
        );

        let non_int = heap.alloc_pam_seq(&[Word::int(1), Word::bool(true), Word::int(3)])?;
        assert_eq!(heap.pam_seq_range_sum_i64(non_int, 0, 3)?, None);
        assert_eq!(heap.pam_seq_range_sum_i64(non_int, 1, 2)?, None);

        let big = i64::MAX / 2 + 10;
        let overflow_seq = heap.alloc_pam_seq(&[
            Word::int(big),
            Word::int(1),
            Word::int(big),
            Word::int(big),
            Word::int(big),
        ])?;
        assert_eq!(heap.pam_seq_range_sum_i64(overflow_seq, 0, 5)?, None);
        assert_eq!(heap.pam_seq_range_sum_i64(overflow_seq, 0, 3)?, None);
        assert_eq!(heap.pam_seq_range_sum_i64(overflow_seq, 0, 4)?, None);

        // Stress WB(3, 2) left/right joins plus BOTH single and double rotations in both directions.
        let mut right_grown = heap.alloc_pam_seq(&int_words(0, 1))?;
        for k in 1..120i64 {
            let one = heap.alloc_pam_seq(&[Word::int(k)])?;
            let next = heap.pam_seq_concat(right_grown, one)?;
            heap.dec_rc(one)?;
            heap.dec_rc(right_grown)?;
            right_grown = next;
        }
        assert_eq!(heap.pam_seq_to_vec(right_grown)?, int_words(0, 120));

        let mut left_grown = heap.alloc_pam_seq(&[Word::int(119)])?;
        for k in (0..119i64).rev() {
            let one = heap.alloc_pam_seq(&[Word::int(k)])?;
            let next = heap.pam_seq_concat(one, left_grown)?;
            heap.dec_rc(one)?;
            heap.dec_rc(left_grown)?;
            left_grown = next;
        }
        assert_eq!(heap.pam_seq_to_vec(left_grown)?, int_words(0, 120));

        // Asymmetric slice + re-concat cycles trigger double rotations in both left and right joins.
        let mut cur = heap.alloc_pam_seq(&int_words(0, 64))?;
        for cut in [1u64, 2, 3, 5, 7, 13, 19, 31, 47, 59, 61, 62, 63] {
            let left = heap.pam_seq_slice(cur, 0, cut)?;
            let right = heap.pam_seq_slice(cur, cut, 64)?;
            let merged_lr = heap.pam_seq_concat(left, right)?;
            let merged_rl = heap.pam_seq_concat(right, left)?;
            assert_eq!(heap.pam_seq_len(merged_lr)?, 64);
            assert_eq!(heap.pam_seq_len(merged_rl)?, 64);
            heap.dec_rc(left)?;
            heap.dec_rc(right)?;
            heap.dec_rc(merged_lr)?;
            heap.dec_rc(cur)?;
            cur = merged_rl;
        }

        // Skewed concat patterns that force double-left and double-right rotations.
        let mut skew_l = heap.alloc_pam_seq(&int_words(0, 2))?;
        let mut skew_r = heap.alloc_pam_seq(&int_words(0, 2))?;
        for k in 1..25i64 {
            let block = heap.alloc_pam_seq(&int_words(k * 10, k * 10 + 3))?;
            let a = heap.pam_seq_concat(skew_l, block)?;
            let b = heap.pam_seq_slice(a, 1, heap.pam_seq_len(a)?)?;
            heap.dec_rc(a)?;
            heap.dec_rc(skew_l)?;
            skew_l = b;

            let c = heap.pam_seq_concat(block, skew_r)?;
            let clen = heap.pam_seq_len(c)?;
            let d = heap.pam_seq_slice(c, 0, clen - 1)?;
            heap.dec_rc(c)?;
            heap.dec_rc(skew_r)?;
            skew_r = d;
            heap.dec_rc(block)?;
        }
        assert_eq!(heap.pam_seq_len(skew_l)?, 50);
        assert_eq!(heap.pam_seq_len(skew_r)?, 50);

        for w in [
            empty,
            base,
            c_lr,
            c_rl,
            full_slice,
            empty_slice,
            short_seq,
            pmap_with_seq_keys,
            non_int,
            overflow_seq,
            right_grown,
            left_grown,
            cur,
            skew_l,
            skew_r,
        ] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "testing raw-Word pmap_struct_diff across all 4 modes"
)]
#[test]
fn pmap_struct_diff_all_modes_added_removed_changed_and_shared() -> TestRes {
    let mut heap = RtHeap::new();

    // SAFETY: All words are scalars or live objects owned by `heap`.
    unsafe {
        let old_pairs: Vec<(Word, Word)> = (0..20i64)
            .filter(|k| k % 3 != 0)
            .map(|k| (Word::int(k), Word::int(k * 10)))
            .collect();
        let new_pairs: Vec<(Word, Word)> = (0..20i64)
            .filter(|k| k % 4 != 0)
            .map(|k| {
                (
                    Word::int(k),
                    Word::int(if k % 5 == 0 { k * 100 } else { k * 10 }),
                )
            })
            .collect();
        let m_old = heap.alloc_pmap(&old_pairs)?;
        let m_new = heap.alloc_pmap(&new_pairs)?;
        let m_empty = heap.alloc_pmap(&[])?;

        for mode in 0..=3u8 {
            let atoms = PMapDiffAtoms {
                mode,
                ..DIFF_ATOMS_SYM
            };
            let d1 = heap.pmap_struct_diff(m_old, m_new, atoms)?;
            let d2 = heap.pmap_struct_diff(m_new, m_old, atoms)?;
            let d_same = heap.pmap_struct_diff(m_old, m_old, atoms)?;
            let d_from_empty = heap.pmap_struct_diff(m_empty, m_new, atoms)?;
            let d_to_empty = heap.pmap_struct_diff(m_old, m_empty, atoms)?;
            assert_eq!(heap.pmap_len(d_same)?, 0);
            if mode == 1 {
                assert_eq!(heap.pmap_len(d_from_empty)?, 0);
                assert_eq!(heap.pmap_len(d_to_empty)?, heap.pmap_len(m_old)?);
            } else if mode == 2 || mode == 3 {
                assert_eq!(heap.pmap_len(d_from_empty)?, heap.pmap_len(m_new)?);
                assert_eq!(heap.pmap_len(d_to_empty)?, 0);
            } else {
                assert_eq!(heap.pmap_len(d_from_empty)?, heap.pmap_len(m_new)?);
                assert_eq!(heap.pmap_len(d_to_empty)?, heap.pmap_len(m_old)?);
            }
            for w in [d1, d2, d_same, d_from_empty, d_to_empty] {
                heap.dec_rc(w)?;
            }
        }
        for w in [m_old, m_new, m_empty] {
            heap.dec_rc(w)?;
        }
        // Reflexive canonical float diff: -0.0 != +0.0, NaN == NaN, and zero-leak on Closure value error.
        let m_nz = heap.alloc_pmap(&[(Word::int(1), Word::f64(-0.0))])?;
        let m_pz = heap.alloc_pmap(&[(Word::int(1), Word::f64(0.0))])?;
        let d_z = heap.pmap_struct_diff(m_nz, m_pz, DIFF_ATOMS_SYM)?;
        assert_eq!(heap.pmap_len(d_z)?, 1);
        let m_nan1 = heap.alloc_pmap(&[(Word::int(1), Word::f64(f64::NAN))])?;
        let m_nan2 = heap.alloc_pmap(&[(Word::int(1), Word::f64(f64::NAN))])?;
        let d_nan = heap.pmap_struct_diff(m_nan1, m_nan2, DIFF_ATOMS_SYM)?;
        assert_eq!(heap.pmap_len(d_nan)?, 0);
        let clo1 = heap.alloc_closure(0x1000, 1, &[Word::int(1)])?;
        let clo2 = heap.alloc_closure(0x2000, 1, &[Word::int(2)])?;
        let m_c1 = heap.alloc_pmap(&[(Word::int(1), clo1), (Word::int(2), Word::int(20))])?;
        let m_c2 = heap.alloc_pmap(&[(Word::int(1), clo2), (Word::int(2), Word::int(20))])?;
        assert!(heap.pmap_struct_diff(m_c1, m_c2, DIFF_ATOMS_SYM).is_err());
        for w in [
            m_nz, m_pz, d_z, m_nan1, m_nan2, d_nan, clo1, clo2, m_c1, m_c2,
        ] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "OOM zero-leak sweep across PamSeq and pmap_struct_diff"
)]
fn sweep_oom<S, Setup, Op, Cleanup>(
    max_delta: u64,
    step: u64,
    mut setup: Setup,
    mut op: Op,
    mut cleanup: Cleanup,
) -> Result<usize, RtError>
where
    Setup: FnMut(&mut RtHeap) -> Result<S, RtError>,
    Op: FnMut(&mut RtHeap, &S) -> Result<Word, RtError>,
    Cleanup: FnMut(&mut RtHeap, S) -> Result<(), RtError>,
{
    // SAFETY: All words belong to the test-local RtHeap.
    unsafe {
        let base_bytes = {
            let mut probe = RtHeap::new();
            let st = setup(&mut probe)?;
            let b = probe.stats().live_bytes.max(probe.stats().peak_live_bytes);
            cleanup(&mut probe, st)?;
            assert_eq!(probe.live_objects(), 0);
            b
        };
        let mut oom_hits = 0usize;
        let mut delta = 0u64;
        while delta <= max_delta {
            let mut h = RtHeap::with_memory_limit(base_bytes + delta);
            let st = setup(&mut h)?;
            let pre_objs = h.live_objects();
            match op(&mut h, &st) {
                Ok(out) => h.dec_rc(out)?,
                Err(_) => oom_hits += 1,
            }
            assert_eq!(h.live_objects(), pre_objs);
            cleanup(&mut h, st)?;
            assert_eq!(h.live_objects(), 0);
            delta += step;
        }
        Ok(oom_hits)
    }
}

#[expect(
    unsafe_code,
    reason = "OOM zero-leak sweep tests on PamSeq and pmap_struct_diff"
)]
#[test]
fn pam_seq_and_diff_oom_sweeps_preserve_zero_leaks() -> TestRes {
    let items_a = int_words(0, 32);
    let items_b = int_words(32, 35);

    // SAFETY: All words belong to the test-local RtHeap.
    unsafe {
        let h1 = sweep_oom(
            1600,
            32,
            |_| Ok(()),
            |h, ()| h.alloc_pam_seq(&items_a),
            |_, ()| Ok(()),
        )?;
        assert!(h1 > 5);

        let h2 = sweep_oom(
            1200,
            32,
            |h| h.alloc_pam_seq(&items_a),
            |h, &a| h.pam_seq_slice(a, 5, 25),
            |h, a| h.dec_rc(a),
        )?;
        assert!(h2 > 3);

        let h3 = sweep_oom(
            1600,
            32,
            |h| Ok((h.alloc_pam_seq(&items_a)?, h.alloc_pam_seq(&items_b)?)),
            |h, &(a, b)| h.pam_seq_concat(a, b),
            |h, (a, b)| {
                h.dec_rc(a)?;
                h.dec_rc(b)
            },
        )?;
        assert!(h3 > 3);

        let h4 = sweep_oom(
            1600,
            32,
            |h| Ok((h.alloc_pam_seq(&items_b)?, h.alloc_pam_seq(&items_a)?)),
            |h, &(b, a)| h.pam_seq_concat(b, a),
            |h, (b, a)| {
                h.dec_rc(b)?;
                h.dec_rc(a)
            },
        )?;
        assert!(h4 > 3);

        // Exhaustively trigger BOTH single and double left/right WB(3, 2) rotations
        // (including `pam_seq_rotate_right` double rotation & OOM cleanup inside every rotation).
        let mut h_rot = RtHeap::new();
        let mut rot_a = h_rot.alloc_pam_seq(&int_words(0, 1))?;
        for n in 1..40i64 {
            let blk = h_rot.alloc_pam_seq(&int_words(n * 100, n * 100 + 3))?;
            let joined = h_rot.pam_seq_concat(rot_a, blk)?;
            let tail_s = h_rot.pam_seq_slice(joined, 0, h_rot.pam_seq_len(joined)? - 1)?;
            h_rot.dec_rc(rot_a)?;
            h_rot.dec_rc(blk)?;
            h_rot.dec_rc(joined)?;
            rot_a = tail_s;
        }
        // Build right-heavy inner child on left spine so `pam_seq_rotate_right` hits `lrw >= 2 * llw`.
        let p1 = h_rot.alloc_pam_seq(&int_words(0, 1))?;
        let p4 = h_rot.alloc_pam_seq(&int_words(1, 6))?;
        let right_heavy_left = h_rot.pam_seq_concat(p1, p4)?;
        let p_mid = h_rot.alloc_pam_seq(&int_words(6, 7))?;
        let p_big = h_rot.alloc_pam_seq(&int_words(7, 45))?;
        let combined_l = h_rot.pam_seq_concat(right_heavy_left, p_mid)?;
        let combined_all = h_rot.pam_seq_concat(combined_l, p_big)?;
        for cut in 1..40u64 {
            let sl = h_rot.pam_seq_slice(combined_all, cut, 45)?;
            let sr = h_rot.pam_seq_slice(combined_all, 0, cut)?;
            let r1 = h_rot.pam_seq_concat(sl, sr)?;
            let r2 = h_rot.pam_seq_concat(sr, sl)?;
            h_rot.dec_rc(sl)?;
            h_rot.dec_rc(sr)?;
            h_rot.dec_rc(r1)?;
            h_rot.dec_rc(r2)?;
        }
        // Reverse-skewed left-heavy right child for symmetric double rotations on every cut.
        let q1 = h_rot.alloc_pam_seq(&int_words(0, 5))?;
        let q2 = h_rot.alloc_pam_seq(&int_words(5, 6))?;
        let left_heavy_right = h_rot.pam_seq_concat(q1, q2)?;
        let q_all = h_rot.pam_seq_concat(p_big, left_heavy_right)?;
        for cut in 1..40u64 {
            let s1 = h_rot.pam_seq_slice(q_all, 0, cut)?;
            let s2 = h_rot.pam_seq_slice(q_all, cut, 44)?;
            let m = h_rot.pam_seq_concat(s2, s1)?;
            h_rot.dec_rc(s1)?;
            h_rot.dec_rc(s2)?;
            h_rot.dec_rc(m)?;
        }
        for w in [
            rot_a,
            p1,
            p4,
            right_heavy_left,
            p_mid,
            p_big,
            combined_l,
            combined_all,
            q1,
            q2,
            left_heavy_right,
            q_all,
        ] {
            h_rot.dec_rc(w)?;
        }
        assert_eq!(h_rot.live_objects(), 0);

        // Tight OOM sweeps (step = 8) on rotation-triggering slices & concats.
        let big48 = int_words(0, 48);
        let h_rot_oom1 = sweep_oom(
            1800,
            8,
            |h| {
                let s1 = h.alloc_pam_seq(&int_words(0, 1))?;
                let s5 = h.alloc_pam_seq(&int_words(1, 6))?;
                let rhl = h.pam_seq_concat(s1, s5)?;
                let b48 = h.alloc_pam_seq(&big48)?;
                Ok((s1, s5, rhl, b48))
            },
            |h, &(_, _, rhl, b48)| h.pam_seq_concat(rhl, b48),
            |h, (s1, s5, rhl, b48)| {
                h.dec_rc(s1)?;
                h.dec_rc(s5)?;
                h.dec_rc(rhl)?;
                h.dec_rc(b48)
            },
        )?;
        assert!(h_rot_oom1 >= 1);
        let h_rot_oom2 = sweep_oom(
            1800,
            8,
            |h| {
                let s5 = h.alloc_pam_seq(&int_words(0, 5))?;
                let s1 = h.alloc_pam_seq(&int_words(5, 6))?;
                let lhr = h.pam_seq_concat(s5, s1)?;
                let b48 = h.alloc_pam_seq(&big48)?;
                Ok((s5, s1, lhr, b48))
            },
            |h, &(_, _, lhr, b48)| h.pam_seq_concat(b48, lhr),
            |h, (s5, s1, lhr, b48)| {
                h.dec_rc(s5)?;
                h.dec_rc(s1)?;
                h.dec_rc(lhr)?;
                h.dec_rc(b48)
            },
        )?;
        assert!(h_rot_oom2 >= 1);
        let h_rot_oom3 = sweep_oom(
            1600,
            8,
            |h| {
                let s1 = h.alloc_pam_seq(&int_words(0, 1))?;
                let s5 = h.alloc_pam_seq(&int_words(1, 6))?;
                let rhl = h.pam_seq_concat(s1, s5)?;
                let p_mid = h.alloc_pam_seq(&int_words(6, 7))?;
                let p_big = h.alloc_pam_seq(&int_words(7, 45))?;
                let cl = h.pam_seq_concat(rhl, p_mid)?;
                let all = h.pam_seq_concat(cl, p_big)?;
                Ok([s1, s5, rhl, p_mid, p_big, cl, all])
            },
            |h, ws| h.pam_seq_slice(ws[6], 1, 45),
            |h, ws| {
                for w in ws {
                    h.dec_rc(w)?;
                }
                Ok(())
            },
        )?;
        assert!(h_rot_oom3 >= 1);
        let h_rot_oom4 = sweep_oom(
            1600,
            8,
            |h| {
                let q1 = h.alloc_pam_seq(&int_words(0, 5))?;
                let q2 = h.alloc_pam_seq(&int_words(5, 6))?;
                let lhr = h.pam_seq_concat(q1, q2)?;
                let p_big = h.alloc_pam_seq(&int_words(7, 45))?;
                let all = h.pam_seq_concat(p_big, lhr)?;
                Ok([q1, q2, lhr, p_big, all])
            },
            |h, ws| h.pam_seq_slice(ws[4], 0, 40),
            |h, ws| {
                for w in ws {
                    h.dec_rc(w)?;
                }
                Ok(())
            },
        )?;
        assert!(h_rot_oom4 >= 1);

        let old_pairs: Vec<(Word, Word)> = (0..12i64)
            .filter(|k| k % 3 != 0)
            .map(|k| (Word::int(k), Word::int(k)))
            .collect();
        let new_pairs: Vec<(Word, Word)> = (0..12i64)
            .filter(|k| k % 4 != 0)
            .map(|k| (Word::int(k), Word::int(if k % 5 == 0 { k + 99 } else { k })))
            .collect();
        let h5 = sweep_oom(
            2400,
            32,
            |h| Ok((h.alloc_pmap(&old_pairs)?, h.alloc_pmap(&new_pairs)?)),
            |h, &(a, b)| h.pmap_struct_diff(a, b, DIFF_ATOMS_SYM),
            |h, (a, b)| {
                h.dec_rc(a)?;
                h.dec_rc(b)
            },
        )?;
        assert!(h5 > 5);

        let h6 = sweep_oom(
            2000,
            32,
            |h| Ok((h.alloc_pmap(&[])?, h.alloc_pmap(&new_pairs)?)),
            |h, &(a, b)| h.pmap_struct_diff(a, b, DIFF_ATOMS_SYM),
            |h, (a, b)| {
                h.dec_rc(a)?;
                h.dec_rc(b)
            },
        )?;
        assert!(h6 > 3);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises raw-Word pam_seq carrier helpers"
)]
fn pam_seq_carrier_mask_and_first_non_atom_coverage() -> TestRes {
    let mut h = RtHeap::new();
    // SAFETY: All heap Words belong exclusively to local `h`.
    unsafe {
        let empty = h.alloc_pam_seq_empty()?;
        assert_eq!(h.pam_seq_carrier_mask(empty)?, 0);
        assert_eq!(h.pam_seq_first_non_atom(empty)?, None);
        assert!(h.pam_seq_carrier_mask(Word::int(1)).is_err());
        assert!(h.pam_seq_first_non_atom(Word::int(1)).is_err());

        let user_ap = h.alloc_atom_payload(7, Word::int(1))?;
        let internal_ap = h.alloc_atom_payload(u32::MAX - 3, Word::int(2))?;
        let big_i = h.alloc_bigint(1, &[42])?;
        let rope = h.alloc_rope_str("abc")?;

        let atoms_only = h.alloc_pam_seq(&[Word::atom(1), user_ap, Word::atom(2)])?;
        assert_eq!(h.pam_seq_carrier_mask(atoms_only)?, 0);
        assert_eq!(h.pam_seq_first_non_atom(atoms_only)?, None);

        // Exercise left descent, root match, right descent, and all carrier kinds.
        let left_hit = h.alloc_pam_seq(&[big_i, Word::atom(1), Word::atom(2)])?;
        assert_eq!(h.pam_seq_carrier_mask(left_hit)?, 1);
        assert_eq!(h.pam_seq_first_non_atom(left_hit)?, Some(big_i));

        let mid_hit = h.alloc_pam_seq(&[Word::atom(1), Word::f64(2.5), Word::atom(2)])?;
        assert_eq!(h.pam_seq_carrier_mask(mid_hit)?, 2);
        assert_eq!(h.pam_seq_first_non_atom(mid_hit)?, Some(Word::f64(2.5)));

        let right_hit = h.alloc_pam_seq(&[Word::atom(1), Word::atom(2), internal_ap])?;
        assert_eq!(h.pam_seq_carrier_mask(right_hit)?, 4);
        assert_eq!(h.pam_seq_first_non_atom(right_hit)?, Some(internal_ap));

        let other_hit = h.alloc_pam_seq(&[Word::atom(1), rope, Word::bool(true)])?;
        assert_eq!(h.pam_seq_carrier_mask(other_hit)?, 8);
        assert_eq!(h.pam_seq_first_non_atom(other_hit)?, Some(rope));

        for w in [
            empty,
            user_ap,
            internal_ap,
            big_i,
            rope,
            atoms_only,
            left_hit,
            mid_hit,
            right_hit,
            other_hit,
        ] {
            h.dec_rc(w)?;
        }
        assert_eq!(h.live_objects(), 0);
    }
    Ok(())
}
