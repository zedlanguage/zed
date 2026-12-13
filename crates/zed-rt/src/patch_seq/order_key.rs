//! Dense immutable order keys for `O(log n)` sparse [`crate::HeapOriginSeq`]
//! splice/patch without shifting unmodified entries.
//!
//! Each entry in `HeapOriginSeq::entries` (`ObjTag::PamSeq`) stores a 3-tuple
//! `(origin_key, val, order_key)` in strictly ascending `order_key` order,
//! while `origin_index` (`ObjTag::PMap`) maps `origin_key -> order_key`.
//!
//! - Normal keys are inline scalar `Word::int(base)` spaced by
//!   `ORDER_KEY_STEP = 1 << 30`, keeping `i64::MIN` and `i64::MAX` reserved as
//!   strict open lower/upper sentinels.
//! - When repeated midpoint bisections narrow an integer gap to `<= 1`, a dense
//!   fractional key `Tuple([Word::int(base), BytesSlice(frac)])` (where `frac`
//!   is non-empty with last byte `!= 0`) is allocated strictly between its
//!   neighbors, guaranteeing zero relabeling of existing nodes.

use std::cmp::Ordering;

use crate::heap::{RtError, RtHeap};
use crate::patch_seq_apply::release_words;
use crate::word::Word;

pub(crate) const ORDER_KEY_STEP: i64 = 1i64 << 30;

/// Returns the initial spaced order key for entry `rank` out of `total` entries.
#[inline]
pub(crate) fn initial_order_key(rank: usize, total: usize) -> Word {
    let step = if (total as i128) * (ORDER_KEY_STEP as i128) < i64::MAX as i128 {
        ORDER_KEY_STEP
    } else {
        1
    };
    Word::int((rank as i64).saturating_mul(step))
}

#[inline]
fn unpack_order_key(
    heap: &RtHeap,
    key: Word,
) -> Result<(i64, crate::bytes::BytesView<'_>), RtError> {
    if let Some(base) = key.as_int() {
        return Ok((base, crate::bytes::BytesView::Borrowed(&[])));
    }
    let parts = heap.tuple_items_inner(key)?;
    let base = parts
        .first()
        .and_then(|w| w.as_int())
        .ok_or(RtError::RefCount {
            reason: "corrupt HeapOriginSeq order key base",
        })?;
    let frac_w = parts.get(1).copied().ok_or(RtError::RefCount {
        reason: "corrupt HeapOriginSeq order key fraction",
    })?;
    let frac = heap.bytes_as_slice_inner(frac_w)?;
    Ok((base, frac))
}

/// Compares two dense order keys with zero heap allocation.
#[inline]
pub(crate) fn cmp_order_key(heap: &RtHeap, a: Word, b: Word) -> Result<Ordering, RtError> {
    if let (Some(ia), Some(ib)) = (a.as_int(), b.as_int()) {
        return Ok(ia.cmp(&ib));
    }
    let (ba, fa) = unpack_order_key(heap, a)?;
    let (bb, fb) = unpack_order_key(heap, b)?;
    Ok(ba.cmp(&bb).then_with(|| fa.as_slice().cmp(fb.as_slice())))
}

/// Finds the current 0-based rank of `target_ok` inside `PamSeq` `root` in
/// `O(log n)` time with **zero heap allocation**.
pub(crate) fn rank_of_order_key(
    heap: &RtHeap,
    root: Word,
    target_ok: Word,
) -> Result<Option<u64>, RtError> {
    let mut cur = root;
    let mut rank = 0u64;
    while let Some((tup, left, right, left_len)) = heap.pam_seq_step_inner(cur) {
        let node_ok = heap.tuple_items_inner(tup)?[2];
        match cmp_order_key(heap, target_ok, node_ok)? {
            Ordering::Less => cur = left,
            Ordering::Equal => return Ok(Some(rank + left_len)),
            Ordering::Greater => {
                rank += left_len + 1;
                cur = right;
            }
        }
    }
    Ok(None)
}

/// Resolves `origin_key` to its current 0-based rank in `O(log n)` with zero allocations.
pub(crate) fn resolve_origin_rank(
    heap: &RtHeap,
    entries_w: Word,
    index_w: Word,
    origin_key: Word,
) -> Result<Option<u64>, RtError> {
    let Some(order_key) = heap.pmap_get_inner(index_w, origin_key)? else {
        return Ok(None);
    };
    let root = heap.pam_seq_root_inner(entries_w)?;
    rank_of_order_key(heap, root, order_key)
}

/// Returns the `order_key` word stored at `rank` in `entries_w` (`O(log n)`).
pub(crate) fn order_key_at_rank(
    heap: &RtHeap,
    entries_w: Word,
    rank: u64,
) -> Result<Word, RtError> {
    let tup = heap.pam_seq_get_inner(entries_w, rank)?;
    Ok(heap.tuple_items_inner(tup)?[2])
}

/// Mints `count` strictly ascending owned order keys strictly between `lo` and `hi`.
pub(crate) fn mint_order_keys_between(
    heap: &mut RtHeap,
    lo: Option<Word>,
    hi: Option<Word>,
    count: usize,
) -> Result<Vec<Word>, RtError> {
    if count == 0 {
        return Ok(Vec::new());
    }
    match (lo, hi) {
        (None, None) => Ok((0..count).map(|j| initial_order_key(j, count)).collect()),
        (Some(l), None) => mint_after(heap, l, count),
        (None, Some(h)) => mint_before(heap, h, count),
        (Some(l), Some(h)) => mint_between(heap, l, h, count),
    }
}

fn mint_after(heap: &mut RtHeap, lo: Word, count: usize) -> Result<Vec<Word>, RtError> {
    let (bl, _) = unpack_order_key(heap, lo)?;
    let room = ((i64::MAX - 1) as i128) - (bl as i128);
    if room >= (count as i128) * (ORDER_KEY_STEP as i128) {
        return Ok((0..count)
            .map(|j| Word::int(bl + (j as i64 + 1) * ORDER_KEY_STEP))
            .collect());
    }
    mint_between(heap, lo, Word::int(i64::MAX), count)
}

fn mint_before(heap: &mut RtHeap, hi: Word, count: usize) -> Result<Vec<Word>, RtError> {
    let (bh, _) = unpack_order_key(heap, hi)?;
    let room = (bh as i128) - ((i64::MIN + 1) as i128);
    if room >= (count as i128) * (ORDER_KEY_STEP as i128) {
        return Ok((0..count)
            .map(|j| Word::int(bh - ((count - j) as i64) * ORDER_KEY_STEP))
            .collect());
    }
    mint_between(heap, Word::int(i64::MIN), hi, count)
}

fn mint_between(heap: &mut RtHeap, lo: Word, hi: Word, count: usize) -> Result<Vec<Word>, RtError> {
    if let (Some(a), Some(b)) = (lo.as_int(), hi.as_int()) {
        let gap = (b as i128) - (a as i128);
        if gap > count as i128 {
            let denom = (count as i128) + 1;
            return Ok((0..count)
                .map(|j| {
                    let v = (a as i128) + (gap * (j as i128 + 1)) / denom;
                    Word::int(v as i64)
                })
                .collect());
        }
    }
    let mut out = Vec::with_capacity(count);
    let mut cur_lo = lo;
    heap.retain_live(cur_lo);
    for _ in 0..count {
        let mid = match mint_one_between(heap, cur_lo, hi) {
            Ok(w) => w,
            Err(err) => {
                heap.release_live(cur_lo);
                release_words(heap, out);
                return Err(err);
            }
        };
        heap.release_live(cur_lo);
        heap.retain_live(mid);
        cur_lo = mid;
        out.push(mid);
    }
    heap.release_live(cur_lo);
    Ok(out)
}

fn mint_one_between(heap: &mut RtHeap, lo: Word, hi: Word) -> Result<Word, RtError> {
    let (base, bytes) = {
        let (ba, fa) = unpack_order_key(heap, lo)?;
        let (bb, fb) = unpack_order_key(heap, hi)?;
        let diff = (bb as i128) - (ba as i128);
        if diff >= 2 {
            return Ok(Word::int(((ba as i128 + bb as i128) / 2) as i64));
        }
        if diff == 1 {
            (ba, next_above(&fa))
        } else {
            (ba, midpoint_bytes(&fa, &fb))
        }
    };
    alloc_frac_order_key(heap, base, &bytes)
}

/// Returns a non-empty byte string strictly greater than `s` with `O(log k)`
/// prefix-free tiered counter length under repeated same-gap splices.
fn next_above(s: &[u8]) -> Vec<u8> {
    let esc = s.iter().take_while(|&&b| b == 0xFF).count();
    let rest = &s[esc..];
    if rest.is_empty() || rest[0] < 0x80 {
        let mut out = Vec::with_capacity(esc + 1);
        out.resize(esc, 0xFF);
        out.push(0x80);
        return out;
    }
    let len = (!rest[0]).leading_zeros() as usize;
    let prefix_mask = 0xFFu8 << (8 - len);
    let max_first = prefix_mask | ((1u8 << (7 - len)) - 1);
    let mut val = 0u64;
    let mut max_val = u64::from(max_first);
    for i in 0..len {
        val = (val << 8) | u64::from(rest.get(i).copied().unwrap_or(0));
        if i > 0 {
            max_val = (max_val << 8) | 0xFF;
        }
    }
    if val < max_val {
        let next = val + 1;
        let mut out = Vec::with_capacity(esc + len);
        out.resize(esc, 0xFF);
        for i in (0..len).rev() {
            out.push(((next >> (8 * i)) & 0xFF) as u8);
        }
        return out;
    }
    if len < 7 {
        let mut out = Vec::with_capacity(esc + len + 1);
        out.resize(esc, 0xFF);
        out.push(0xFFu8 << (7 - len));
        out.resize(esc + len + 1, 0);
        return out;
    }
    let mut out = Vec::with_capacity(esc + 2);
    out.resize(esc + 1, 0xFF);
    out.push(0x80);
    out
}

/// Returns a non-empty byte string strictly in `([] , tail)` when `tail[0] >= 2`,
/// using the dual `O(log k)` descending tiered counter so repeated inserts
/// immediately after a fixed left neighbor also stay logarithmic in key length.
fn prev_below(tail: &[u8]) -> Vec<u8> {
    let b0 = tail[0];
    if b0 > 0x7F {
        return vec![0x7F];
    }
    let len = b0.leading_zeros() as usize;
    let min_first = 1u8 << (7 - len);
    let mut val = 0u64;
    let min_val = u64::from(min_first) << (8 * (len - 1));
    for i in 0..len {
        val = (val << 8) | u64::from(tail.get(i).copied().unwrap_or(0));
    }
    if val > min_val {
        let prev = val - 1;
        let mut out = Vec::with_capacity(len);
        for i in (0..len).rev() {
            out.push(((prev >> (8 * i)) & 0xFF) as u8);
        }
        return out;
    }
    if len < 6 {
        let mut out = Vec::with_capacity(len + 1);
        out.push(min_first - 1);
        out.resize(len + 1, 0xFF);
        return out;
    }
    vec![0x01, 0x80]
}

fn midpoint_bytes(fa: &[u8], fb: &[u8]) -> Vec<u8> {
    let max_len = fa.len().max(fb.len());
    for idx in 0..max_len {
        let a_i = fa.get(idx).copied().unwrap_or(0);
        let b_i = fb.get(idx).copied().unwrap_or(0);
        if a_i < b_i {
            if b_i - a_i >= 2 {
                if idx >= fa.len() {
                    let tail = prev_below(&fb[idx..]);
                    let mut out = Vec::with_capacity(idx + tail.len());
                    out.extend_from_slice(fa);
                    out.resize(idx, 0);
                    out.extend_from_slice(&tail);
                    return out;
                }
                let mut out = Vec::with_capacity(idx + 1);
                out.extend_from_slice(&fa[..idx]);
                out.push(a_i + (b_i - a_i) / 2);
                return out;
            }
            let suffix = if idx + 1 < fa.len() {
                next_above(&fa[idx + 1..])
            } else {
                vec![0x80]
            };
            let mut out = Vec::with_capacity(idx + 1 + suffix.len());
            if idx < fa.len() {
                out.extend_from_slice(&fa[..=idx]);
            } else {
                out.extend_from_slice(fa);
                out.resize(idx + 1, 0);
            }
            out.extend_from_slice(&suffix);
            return out;
        }
    }
    let mut out = fa.to_vec();
    out.push(0x80);
    out
}

fn alloc_frac_order_key(heap: &mut RtHeap, base: i64, frac: &[u8]) -> Result<Word, RtError> {
    let bytes_w = heap.alloc_bytes(frac)?;
    let res = heap.alloc_tuple_inner(&[Word::int(base), bytes_w]);
    heap.release_live(bytes_w);
    res
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn order_key_boundary_fractional_and_oom_paths() {
        let mut heap = RtHeap::new();
        assert_eq!(initial_order_key(3, usize::MAX), Word::int(3));
        assert!(
            mint_order_keys_between(&mut heap, None, None, 0)
                .unwrap()
                .is_empty()
        );
        let fresh = mint_order_keys_between(&mut heap, None, None, 2).unwrap();
        assert_eq!(fresh, vec![Word::int(0), Word::int(ORDER_KEY_STEP)]);

        // Near i64::MAX (`mint_after` fallback into dense fractional keys).
        let near_max = Word::int(i64::MAX - 1);
        let after = mint_order_keys_between(&mut heap, Some(near_max), None, 3).unwrap();
        let mut prev = near_max;
        for &k in &after {
            assert_eq!(cmp_order_key(&heap, prev, k).unwrap(), Ordering::Less);
            prev = k;
        }
        assert_eq!(
            cmp_order_key(&heap, prev, Word::int(i64::MAX)).unwrap(),
            Ordering::Less
        );

        // Near i64::MIN (`mint_before` fallback into dense fractional keys).
        let near_min = Word::int(i64::MIN + 1);
        let before = mint_order_keys_between(&mut heap, None, Some(near_min), 3).unwrap();
        let mut prev = Word::int(i64::MIN);
        for &k in &before {
            assert_eq!(cmp_order_key(&heap, prev, k).unwrap(), Ordering::Less);
            prev = k;
        }
        assert_eq!(
            cmp_order_key(&heap, prev, near_min).unwrap(),
            Ordering::Less
        );

        // Fractional-vs-fractional midpoint cases (diff >= 2, diff == 1, adjacent bytes, equal).
        assert_eq!(midpoint_bytes(&[0x10], &[0x12]), vec![0x11]);
        assert_eq!(
            midpoint_bytes(&[0x10, 0x10], &[0x10, 0x12]),
            vec![0x10, 0x11]
        );
        assert_eq!(midpoint_bytes(&[0x10], &[0x11]), vec![0x10, 0x80]);
        assert_eq!(midpoint_bytes(&[], &[0x01]), vec![0x00, 0x80]);
        assert_eq!(midpoint_bytes(&[0x10], &[0x10]), vec![0x10, 0x80]);

        // Tier transitions and logarithmic length bounds for `next_above` and `prev_below`.
        let mut asc = Vec::new();
        for _ in 0..9_000 {
            let nxt = next_above(&asc);
            assert!(asc < nxt);
            assert!(nxt.len() <= 3);
            asc = nxt;
        }
        assert_eq!(
            next_above(&[0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]),
            vec![0xFF, 0x80]
        );
        assert_eq!(next_above(&[0x10]), vec![0x80]);
        let mut desc = vec![0x80];
        for _ in 0..9_000 {
            let prv = midpoint_bytes(&[], &desc);
            assert!(prv < desc);
            assert!(prv.len() <= 3);
            desc = prv;
        }
        assert_eq!(prev_below(&[0x02, 0, 0, 0, 0, 0]), vec![0x01, 0x80]);
        assert_eq!(midpoint_bytes(&[0x10, 0x80], &[0x11]), vec![0x10, 0x81]);

        let mid_int = mint_one_between(&mut heap, after[0], Word::int(i64::MAX)).unwrap();
        assert_eq!(
            cmp_order_key(&heap, after[0], mid_int).unwrap(),
            Ordering::Less
        );
        let frac_lo = alloc_frac_order_key(&mut heap, 10, &[0x40]).unwrap();
        let frac_same = alloc_frac_order_key(&mut heap, 10, &[0x80]).unwrap();
        let frac_mid = mint_one_between(&mut heap, frac_lo, frac_same).unwrap();
        assert_eq!(
            cmp_order_key(&heap, frac_lo, frac_mid).unwrap(),
            Ordering::Less
        );
        assert_eq!(
            cmp_order_key(&heap, frac_mid, frac_same).unwrap(),
            Ordering::Less
        );
        let frac_hi = alloc_frac_order_key(&mut heap, 14, &[0x40]).unwrap();
        let int_mid = mint_one_between(&mut heap, frac_lo, frac_hi).unwrap();
        assert_eq!(int_mid, Word::int(12));
        let empty_rank = rank_of_order_key(&heap, Word::unit(), Word::int(0)).unwrap();
        assert_eq!(empty_rank, None);

        // Corrupt tuple encodings rejected cleanly by unpack_order_key and cmp_order_key.
        assert!(unpack_order_key(&heap, Word::unit()).is_err());
        assert!(cmp_order_key(&heap, Word::unit(), Word::int(0)).is_err());
        assert!(cmp_order_key(&heap, Word::int(0), Word::unit()).is_err());
        let bad_base = heap
            .alloc_tuple_inner(&[Word::unit(), Word::unit()])
            .unwrap();
        assert!(matches!(
            unpack_order_key(&heap, bad_base),
            Err(RtError::RefCount { .. })
        ));
        let bad_frac = heap.alloc_tuple_inner(&[Word::int(0)]).unwrap();
        assert!(matches!(
            unpack_order_key(&heap, bad_frac),
            Err(RtError::RefCount { .. })
        ));
        let bad_bytes = heap
            .alloc_tuple_inner(&[Word::int(0), Word::int(1)])
            .unwrap();
        assert!(unpack_order_key(&heap, bad_bytes).is_err());

        release_words(&mut heap, after);
        release_words(&mut heap, before);
        heap.release_live(mid_int);
        heap.release_live(frac_lo);
        heap.release_live(frac_same);
        heap.release_live(frac_mid);
        heap.release_live(frac_hi);
        heap.release_live(bad_base);
        heap.release_live(bad_frac);
        heap.release_live(bad_bytes);
        assert_eq!(heap.live_objects(), 0);

        // OOM inside `alloc_frac_order_key` and `mint_between` cleans up all partial allocations.
        let mut tiny = RtHeap::with_memory_limit(16);
        assert!(matches!(
            alloc_frac_order_key(&mut tiny, 0, &[0x80]),
            Err(RtError::OutOfMemory { .. })
        ));
        assert_eq!(tiny.live_objects(), 0);
        let mut tight = RtHeap::with_memory_limit(128);
        let err = mint_order_keys_between(&mut tight, Some(Word::int(0)), Some(Word::int(1)), 8);
        assert!(matches!(err, Err(RtError::OutOfMemory { .. })));
        assert_eq!(tight.live_objects(), 0);
    }
}
