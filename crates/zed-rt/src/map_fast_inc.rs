//! Single-probe fused `pmap_inc_or_insert` fast path for [`ObjTag::FlatMap`].
//!
//! Eliminates the double-probe overhead of `m.set(k, (m[k] else 0) + delta)` on
//! uniquely-owned (`rc == 1`) open-addressed [`ObjTag::FlatMap`] tables while
//! preserving 100% canonical deterministic key order, arbitrary-precision `BigInt`
//! overflow fallback, and persistent AVL [`ObjTag::PMap`] copy-on-write on `rc > 1`.

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::map_fast::robin_hood_place_new;
use crate::owned::{OwnedWord, ReleaseError};
use crate::word::{Word, tag};

impl RtHeap {
    /// Safe heap-validated wrapper around [`Self::pmap_inc_or_insert`].
    ///
    /// Validates that both `map` and `key` belong to `self` before executing the
    /// fused single-probe increment-or-insert. On any ownership, tag, hashability,
    /// or OOM error, leaves `map` unconsumed and returns it inside [`ReleaseError`]
    /// so the caller can recover or release it on its true heap without leaking.
    pub fn pmap_inc_or_insert_owned(
        &mut self,
        map: OwnedWord,
        key: &OwnedWord,
        delta: i64,
    ) -> Result<OwnedWord, ReleaseError> {
        let map_word = match self.check_owned(&map) {
            Ok(w) => w,
            Err(error) => return Err(ReleaseError { owned: map, error }),
        };
        let key_word = match self.check_owned(key) {
            Ok(w) => w,
            Err(error) => return Err(ReleaseError { owned: map, error }),
        };
        #[expect(
            unsafe_code,
            reason = "both OwnedWord handles were validated to belong to `self` above"
        )]
        // SAFETY: `check_owned` verified both `map` and `key` are either valid scalars or
        // live heap objects allocated by `self`, and `map` transfers its owned reference.
        match unsafe { self.pmap_inc_or_insert(map_word, key_word, delta) } {
            Ok(out) => Ok(self.wrap_allocated(out)),
            Err(error) => Err(ReleaseError { owned: map, error }),
        }
    }

    /// Fused single-probe increment-or-insert: updates `map[key]` by adding `delta`
    /// if present (initializing to `delta` if absent), consuming `map` and borrowing
    /// `key`.
    ///
    /// On uniquely-owned (`rc == 1`) [`ObjTag::FlatMap`] with a `tag::INT` value and
    /// non-overflowing `i64` sum, mutates the slot in-place in a single probe with
    /// zero allocation and zero RC churn. Falls back cleanly on `rc > 1`, table grow,
    /// `PMap`, non-`INT` existing value, or `i64` overflow.
    ///
    /// Prefer [`Self::pmap_inc_or_insert_owned`] in safe Rust.
    ///
    /// # Safety
    /// - If `map.is_heap_ptr()`, `map` must point to a live [`crate::RcHeader`]
    ///   allocated by `self` with an owned reference count (`>= 1`) transferred to
    ///   this call on `Ok(_)` (on `Err(_)`, `map`'s reference count is preserved).
    /// - If `key.is_heap_ptr()`, `key` must point to a live [`crate::RcHeader`]
    ///   allocated by `self` with `refcount >= 1` for the duration of the call.
    /// - Neither `map` nor `key` may be a forged, dangling, or cross-heap pointer.
    #[expect(
        unsafe_code,
        reason = "unsafe-contract raw-Word API; callers must supply live heap words owned by `self`"
    )]
    pub unsafe fn pmap_inc_or_insert(
        &mut self,
        map: Word,
        key: Word,
        delta: i64,
    ) -> Result<Word, RtError> {
        let (ptr, hdr) = self.live_ptr_and_header(map)?;
        // Guard `key != map` so self-insertion falls back to persistent AVL conversion
        // instead of creating an RC cycle (`!need_grow`) or mutating the key (`need_grow`).
        if hdr.tag == ObjTag::FlatMap && self.is_unique_ptr(ptr) && key != map {
            let (len, cap) = (hdr.len, hdr.cap);
            let hash = self.fast_word_hash(key)?;
            if let Some(idx) = self.flat_map_probe_index(ptr, cap as usize, key, hash)? {
                let cur_val = self.flat_map_slots_mut_raw(ptr, cap as usize)[idx].val;
                if cur_val.tag() == tag::INT
                    && let Some(next_i) = (cur_val.payload_bits() as i64).checked_add(delta)
                {
                    self.flat_map_slots_mut_raw(ptr, cap as usize)[idx].val = Word::int(next_i);
                    return Ok(map);
                }
                return self.pmap_inc_fallback(map, key, Some(cur_val), delta);
            }
            let init_val = Word::int(delta);
            self.retain_live(key);
            let need_grow = cap == 0 || (u64::from(len) + 1) * 10 > u64::from(cap) * 7;
            if need_grow {
                return self.flat_map_grow_and_insert(map, ptr, len, cap, hash, key, init_val);
            }
            let slots = self.flat_map_slots_mut_raw(ptr, cap as usize);
            robin_hood_place_new(slots, hash, key, init_val);
            self.set_header_len(ptr, len + 1);
            return Ok(map);
        }
        let existing = self.pmap_get_inner(map, key)?;
        self.pmap_inc_fallback(map, key, existing, delta)
    }

    fn pmap_inc_fallback(
        &mut self,
        map: Word,
        key: Word,
        existing: Option<Word>,
        delta: i64,
    ) -> Result<Word, RtError> {
        let next_val = match existing {
            None => Word::int(delta),
            Some(cur) if cur.tag() == tag::INT => {
                let sum = i128::from(cur.payload_bits() as i64) + i128::from(delta);
                self.word_from_i128(sum)?
            }
            Some(cur) => {
                let (sign, limbs) = self.bigint_parts_inner(cur)?;
                let (nsign, nlimbs) = add_bigint_i64(sign, limbs, delta);
                self.word_from_bigint_parts(nsign, &nlimbs)?
            }
        };
        let out = self.pmap_insert_inner(map, key, next_val);
        self.release_live(next_val);
        out
    }

    fn word_from_i128(&mut self, v: i128) -> Result<Word, RtError> {
        if let Ok(i) = i64::try_from(v) {
            return Ok(Word::int(i));
        }
        let sign = if v < 0 { -1i8 } else { 1i8 };
        let mag = v.unsigned_abs();
        let lo = mag as u64;
        let hi = (mag >> 64) as u64;
        let limbs: &[u64] = if hi == 0 { &[lo] } else { &[lo, hi] };
        self.alloc_bigint(sign, limbs)
    }

    fn word_from_bigint_parts(&mut self, sign: i8, limbs: &[u64]) -> Result<Word, RtError> {
        if sign == 0 || limbs.is_empty() {
            return Ok(Word::int(0));
        }
        if limbs.len() == 1 {
            let m = limbs[0];
            if sign > 0 && m <= i64::MAX as u64 {
                return Ok(Word::int(m as i64));
            }
            if sign < 0 && m <= (i64::MAX as u64) + 1 {
                return Ok(Word::int(m.wrapping_neg() as i64));
            }
        }
        self.alloc_bigint(sign, limbs)
    }
}

fn add_bigint_i64(sign: i8, limbs: &[u64], delta: i64) -> (i8, Vec<u64>) {
    if delta == 0 {
        return (sign, limbs.to_vec());
    }
    let d_sign = if delta < 0 { -1i8 } else { 1i8 };
    let d_mag = delta.unsigned_abs();
    if sign == 0 || limbs.is_empty() {
        return (d_sign, vec![d_mag]);
    }
    if sign == d_sign {
        let mut out = limbs.to_vec();
        let mut carry = d_mag;
        for limb in &mut out {
            let (sum, ov) = limb.overflowing_add(carry);
            *limb = sum;
            carry = u64::from(ov);
            if carry == 0 {
                break;
            }
        }
        if carry != 0 {
            out.push(carry);
        }
        return (sign, out);
    }
    // Opposite signs: subtract smaller magnitude from larger.
    if limbs.len() == 1 && limbs[0] < d_mag {
        return (d_sign, vec![d_mag - limbs[0]]);
    }
    let mut out = limbs.to_vec();
    let mut borrow = d_mag;
    for limb in &mut out {
        let (diff, br) = limb.overflowing_sub(borrow);
        *limb = diff;
        borrow = u64::from(br);
        if borrow == 0 {
            break;
        }
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    if out.is_empty() {
        (0, out)
    } else {
        (sign, out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[expect(
        unsafe_code,
        reason = "unit tests supply live heap words allocated by the same RtHeap"
    )]
    fn inc_raw(h: &mut RtHeap, map: Word, key: Word, delta: i64) -> Result<Word, RtError> {
        // SAFETY: All unit tests in this module pass scalars or live objects owned by `h`.
        unsafe { h.pmap_inc_or_insert(map, key, delta) }
    }

    #[test]
    fn flat_map_inc_or_insert_single_probe_grow_cow_and_bigint_overflow() {
        let mut h = RtHeap::new();
        let mut m = h.alloc_flat_map_empty().unwrap();
        let k1 = Word::small_str("alpha").unwrap();
        let k2 = Word::small_str("beta").unwrap();

        // Insert + in-place single-probe increments.
        m = inc_raw(&mut h, m, k1, 1).unwrap();
        m = inc_raw(&mut h, m, k1, 4).unwrap();
        m = inc_raw(&mut h, m, k2, 7).unwrap();
        assert_eq!(h.pmap_get_inner(m, k1).unwrap(), Some(Word::int(5)));
        assert_eq!(h.pmap_get_inner(m, k2).unwrap(), Some(Word::int(7)));

        // Trigger growth across > 16 keys.
        for i in 0..20i64 {
            m = inc_raw(&mut h, m, Word::int(i), 2).unwrap();
            m = inc_raw(&mut h, m, Word::int(i), 3).unwrap();
        }
        assert_eq!(
            h.pmap_get_inner(m, Word::int(19)).unwrap(),
            Some(Word::int(5))
        );

        // Copy-on-write when rc > 1 preserves snapshot.
        h.inc_rc_inner(m).unwrap();
        let m2 = inc_raw(&mut h, m, k1, 10).unwrap();
        assert_eq!(h.pmap_get_inner(m, k1).unwrap(), Some(Word::int(5)));
        assert_eq!(h.pmap_get_inner(m2, k1).unwrap(), Some(Word::int(15)));
        h.dec_rc_inner(m).unwrap();

        // Signed i64 overflow promotes cleanly to BigInt and increments/decrements back.
        let kmax = Word::int(999);
        let m3 = inc_raw(&mut h, m2, kmax, i64::MAX).unwrap();
        let m4 = inc_raw(&mut h, m3, kmax, 2).unwrap();
        let m5 = inc_raw(&mut h, m4, kmax, 3).unwrap();
        let got = h.pmap_get_inner(m5, kmax).unwrap().unwrap();
        assert_eq!(
            h.bigint_parts_inner(got).unwrap(),
            (1, [(i64::MAX as u64) + 5].as_slice())
        );

        // Decrement back into i64 range.
        let m6 = inc_raw(&mut h, m5, kmax, -10).unwrap();
        assert_eq!(
            h.pmap_get_inner(m6, kmax).unwrap(),
            Some(Word::int(i64::MAX - 5))
        );

        // Negative overflow and zero delta edge cases.
        let kmin = Word::int(1000);
        let m7 = inc_raw(&mut h, m6, kmin, i64::MIN).unwrap();
        let m8 = inc_raw(&mut h, m7, kmin, -1).unwrap();
        let m9 = inc_raw(&mut h, m8, kmin, 0).unwrap();
        let m10 = inc_raw(&mut h, m9, kmin, 1).unwrap();
        assert_eq!(
            h.pmap_get_inner(m10, kmin).unwrap(),
            Some(Word::int(i64::MIN))
        );

        h.dec_rc_inner(m10).unwrap();
        assert_eq!(h.live_objects(), 0);
    }

    #[test]
    fn inc_or_insert_covers_pmap_cow_missing_key_multilimb_and_errors() {
        let mut h = RtHeap::new();
        let k1 = Word::int(1);
        let k2 = Word::int(2);

        // Non-heap map -> NotHeapPtr; non-map heap object (Tuple) -> TagMismatch.
        assert!(inc_raw(&mut h, Word::int(0), k1, 1).is_err());
        let tup = h.alloc_tuple_inner(&[Word::int(1)]).unwrap();
        assert!(inc_raw(&mut h, tup, k1, 1).is_err());
        h.dec_rc_inner(tup).unwrap();

        // PMap path (hdr.tag != ObjTag::FlatMap): missing key, existing int, BigInt promotion.
        let pm0 = h.alloc_pmap_empty().unwrap();
        let pm1 = inc_raw(&mut h, pm0, k1, 10).unwrap();
        let pm2 = inc_raw(&mut h, pm1, k1, 5).unwrap();
        assert_eq!(h.pmap_get_inner(pm2, k1).unwrap(), Some(Word::int(15)));
        h.dec_rc_inner(pm2).unwrap();

        // Shared FlatMap (rc > 1) with MISSING key exercises `existing == None` in fallback.
        let fm0 = h.alloc_flat_map_empty().unwrap();
        let fm1 = inc_raw(&mut h, fm0, k1, 3).unwrap();
        h.inc_rc_inner(fm1).unwrap();
        let fm2 = inc_raw(&mut h, fm1, k2, 9).unwrap();
        assert_eq!(h.pmap_get_inner(fm1, k2).unwrap(), None);
        assert_eq!(h.pmap_get_inner(fm2, k2).unwrap(), Some(Word::int(9)));
        h.dec_rc_inner(fm1).unwrap();
        h.dec_rc_inner(fm2).unwrap();

        // Unhashable key (Closure) -> Err in fast_word_hash; non-BigInt value -> Err in fallback.
        let fm3 = h.alloc_flat_map_empty().unwrap();
        let cl = h.alloc_closure_inner(0x1000, 1, &[]).unwrap();
        assert!(inc_raw(&mut h, fm3, cl, 1).is_err());
        h.dec_rc_inner(cl).unwrap();
        let fm4 = h.flat_map_insert_inner(fm3, k1, Word::bool(true)).unwrap();
        assert!(inc_raw(&mut h, fm4, k1, 1).is_err());
        h.dec_rc_inner(fm4).unwrap();

        // 2-limb BigInt (i64::MIN + i64::MIN = -2^64, hi != 0), borrow + trailing-zero pop,
        // and exact cancellation to 0 (2^63 + i64::MIN = 0).
        let mut bm = h.alloc_flat_map_empty().unwrap();
        bm = inc_raw(&mut h, bm, k1, i64::MIN).unwrap();
        bm = inc_raw(&mut h, bm, k1, i64::MIN).unwrap();
        let neg_2p64 = h.pmap_get_inner(bm, k1).unwrap().unwrap();
        assert_eq!(
            h.bigint_parts_inner(neg_2p64).unwrap(),
            (-1, [0u64, 1u64].as_slice())
        );
        bm = inc_raw(&mut h, bm, k1, 1).unwrap();
        let neg_2p64_p1 = h.pmap_get_inner(bm, k1).unwrap().unwrap();
        assert_eq!(
            h.bigint_parts_inner(neg_2p64_p1).unwrap(),
            (-1, [u64::MAX].as_slice())
        );
        bm = inc_raw(&mut h, bm, k2, i64::MAX).unwrap();
        bm = inc_raw(&mut h, bm, k2, 1).unwrap();
        bm = inc_raw(&mut h, bm, k2, i64::MIN).unwrap();
        assert_eq!(h.pmap_get_inner(bm, k2).unwrap(), Some(Word::int(0)));
        h.dec_rc_inner(bm).unwrap();
        assert_eq!(h.live_objects(), 0);
    }

    #[test]
    fn bigint_helpers_and_oom_fallbacks_cover_all_branches() {
        // add_bigint_i64: zero/empty, multi-limb carry + push, borrow, sign flip, cancel to 0.
        assert_eq!(add_bigint_i64(0, &[], 5), (1, vec![5]));
        assert_eq!(add_bigint_i64(1, &[], -3), (-1, vec![3]));
        assert_eq!(add_bigint_i64(1, &[u64::MAX], 1), (1, vec![0, 1]));
        assert_eq!(add_bigint_i64(-1, &[u64::MAX, 1], -1), (-1, vec![0, 2]));
        assert_eq!(add_bigint_i64(1, &[5], -10), (-1, vec![5]));
        assert_eq!(add_bigint_i64(-1, &[5], 10), (1, vec![5]));
        assert_eq!(add_bigint_i64(1, &[10, 1], -3), (1, vec![7, 1]));
        assert_eq!(add_bigint_i64(1, &[0, 1], -1), (1, vec![u64::MAX]));
        assert_eq!(add_bigint_i64(1, &[7], -7), (0, vec![]));

        let mut h = RtHeap::new();
        assert_eq!(h.word_from_bigint_parts(0, &[1]).unwrap(), Word::int(0));
        assert_eq!(h.word_from_bigint_parts(1, &[]).unwrap(), Word::int(0));
        let pos_big = h
            .word_from_bigint_parts(1, &[(i64::MAX as u64) + 1])
            .unwrap();
        assert_eq!(
            h.bigint_parts_inner(pos_big).unwrap(),
            (1, [(i64::MAX as u64) + 1].as_slice())
        );
        h.dec_rc_inner(pos_big).unwrap();
        let neg_big = h
            .word_from_bigint_parts(-1, &[(i64::MAX as u64) + 2])
            .unwrap();
        assert_eq!(
            h.bigint_parts_inner(neg_big).unwrap(),
            (-1, [(i64::MAX as u64) + 2].as_slice())
        );
        h.dec_rc_inner(neg_big).unwrap();
        let hi_pos = h.word_from_i128(i128::MAX).unwrap();
        h.dec_rc_inner(hi_pos).unwrap();

        // OOM branches: grow_and_insert, word_from_i128, word_from_bigint_parts, pmap_insert_inner.
        let m0 = h.alloc_flat_map_empty().unwrap();
        h.max_live_bytes = Some(h.stats().live_bytes);
        assert!(inc_raw(&mut h, m0, Word::int(1), 1).is_err());
        assert!(h.word_from_i128(i128::from(i64::MAX) + 1).is_err());
        assert!(h.word_from_bigint_parts(1, &[0, 1]).is_err());
        h.max_live_bytes = None;
        let m1 = inc_raw(&mut h, m0, Word::int(1), i64::MAX).unwrap();
        h.max_live_bytes = Some(h.stats().live_bytes);
        assert!(inc_raw(&mut h, m1, Word::int(1), 1).is_err());
        h.max_live_bytes = None;
        let m2 = inc_raw(&mut h, m1, Word::int(1), 1).unwrap();
        h.max_live_bytes = Some(h.stats().live_bytes);
        assert!(inc_raw(&mut h, m2, Word::int(1), 1).is_err());
        h.max_live_bytes = None;
        h.dec_rc_inner(m2).unwrap();
        assert_eq!(h.live_objects(), 0);
    }

    #[test]
    fn self_insert_flat_map_inc_or_insert_avoids_cycle_leak_and_grow_corruption() {
        // Case 1 (!need_grow): unique FlatMap (cap == 8, len == 1) incremented with itself as key.
        // Without the `key != map` guard, this creates an RC cycle `m -> m` and leaks permanently.
        let mut h = RtHeap::new();
        let m0 = h.alloc_flat_map_empty().unwrap();
        let m1 = inc_raw(&mut h, m0, Word::int(10), 1).unwrap();
        let snap1 = h.alloc_flat_map_empty().unwrap();
        let snap1 = inc_raw(&mut h, snap1, Word::int(10), 1).unwrap();
        let m2 = inc_raw(&mut h, m1, m1, 7).unwrap();
        assert_eq!(h.pmap_get_inner(m2, snap1).unwrap(), Some(Word::int(7)));
        assert_eq!(
            h.pmap_get_inner(m2, Word::int(10)).unwrap(),
            Some(Word::int(1))
        );
        h.dec_rc_inner(snap1).unwrap();
        h.dec_rc_inner(m2).unwrap();
        assert_eq!(h.live_objects(), 0);

        // Case 2 (need_grow): unique FlatMap at load-factor threshold (cap == 8, len == 5)
        // incremented with itself as key. Without the guard, grow drains `m` and zeroes its len
        // while keeping it as a key under the stale 5-entry hash.
        let mut g = h.alloc_flat_map_empty().unwrap();
        let mut pairs = Vec::new();
        for k in 0..5i64 {
            g = inc_raw(&mut h, g, Word::int(k), k + 1).unwrap();
            pairs.push((Word::int(k), Word::int(k + 1)));
        }
        let mut snap5 = h.alloc_flat_map_empty().unwrap();
        for &(k, v) in &pairs {
            snap5 = inc_raw(&mut h, snap5, k, v.as_int().unwrap()).unwrap();
        }
        let g2 = inc_raw(&mut h, g, g, 42).unwrap();
        assert_eq!(h.pmap_get_inner(g2, snap5).unwrap(), Some(Word::int(42)));
        assert_eq!(h.pmap_len_inner(g2).unwrap(), 6);
        h.dec_rc_inner(snap5).unwrap();
        h.dec_rc_inner(g2).unwrap();
        assert_eq!(h.live_objects(), 0);
    }
}
