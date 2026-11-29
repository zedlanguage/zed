//! Stable `O(n)` Least-Significant-Digit (LSD) radix sort for `u32` and `u64` keys.
//!
//! Complexity:
//! - Naive comparison sort (`slice::sort_by_key`) takes `O(n log n)` comparisons.
//! - LSD 8-bit radix sort computes all byte histograms in a single `O(n)` pass,
//!   skips uniform bytes in `O(1)`, sorts `(key, original_index)` pairs in `O(n)`,
//!   and applies the resulting permutation in place via cycle decomposition in
//!   `O(n)` swaps—requiring neither `Clone`, `Copy`, nor `unsafe` for `T`.

/// Stably sorts `items` in ascending order of `key(&item)` (`u32`) in `O(n)` time.
pub fn radix_sort_by_u32<T>(items: &mut [T], mut key: impl FnMut(&T) -> u32) {
    radix_sort_impl::<T, u32, 4>(
        items,
        |item| key(item),
        |k, shift| ((k >> shift) & 0xFF) as usize,
    );
}

/// Stably sorts `items` in ascending order of `key(&item)` (`u64`) in `O(n)` time.
pub fn radix_sort_by_u64<T>(items: &mut [T], mut key: impl FnMut(&T) -> u64) {
    radix_sort_impl::<T, u64, 8>(
        items,
        |item| key(item),
        |k, shift| ((k >> shift) & 0xFF) as usize,
    );
}

fn radix_sort_impl<T, K: Copy + Default, const PASSES: usize>(
    items: &mut [T],
    mut key: impl FnMut(&T) -> K,
    byte_at: fn(K, usize) -> usize,
) {
    let n = items.len();
    if n <= 1 {
        return;
    }
    let mut counts = [[0usize; 256]; PASSES];
    let mut entries: Vec<(K, usize)> = Vec::with_capacity(n);
    for (idx, item) in items.iter().enumerate() {
        let k = key(item);
        for (pass, bucket_counts) in counts.iter_mut().enumerate() {
            bucket_counts[byte_at(k, pass * 8)] += 1;
        }
        entries.push((k, idx));
    }

    let mut scratch: Vec<(K, usize)> = Vec::new();
    let mut in_scratch = false;
    for (pass, bucket_counts) in counts.iter().enumerate() {
        if bucket_counts.contains(&n) {
            continue;
        }
        if scratch.is_empty() {
            scratch.resize(n, (K::default(), 0));
        }
        let shift = pass * 8;
        let mut offsets = [0usize; 256];
        let mut sum = 0usize;
        for b in 0..256 {
            offsets[b] = sum;
            sum += bucket_counts[b];
        }
        let (src, dst) = if in_scratch {
            (&scratch, &mut entries)
        } else {
            (&entries, &mut scratch)
        };
        for &(k, idx) in src {
            let byte = byte_at(k, shift);
            let pos = offsets[byte];
            offsets[byte] = pos + 1;
            dst[pos] = (k, idx);
        }
        in_scratch = !in_scratch;
    }

    let perm = if in_scratch {
        &mut scratch
    } else {
        &mut entries
    };
    apply_permutation(items, perm);
}

/// Applies `perm` (`items[i]` receives old `items[perm[i].1]`) in place in `O(n)`
/// swaps using cycle decomposition (Knuth TAOCP Vol. 3, §5.2).
fn apply_permutation<T, K>(items: &mut [T], perm: &mut [(K, usize)]) {
    for start in 0..items.len() {
        if perm[start].1 == usize::MAX || perm[start].1 == start {
            perm[start].1 = usize::MAX;
            continue;
        }
        let mut cur = start;
        loop {
            let next = perm[cur].1;
            perm[cur].1 = usize::MAX;
            if next == start {
                break;
            }
            items.swap(cur, next);
            cur = next;
        }
    }
}
