//! Shared 8-bit LSD radix sort for `Copy` keys in `zed-num` (`S1-20`).
//!
//! Unifies the 8-pass (`u64`) and 4-pass (`u32`) LSD histogram/scatter loops
//! used by [`crate::CanonF64::sort_slice`] and [`crate::Rat::sort_slice`] while
//! preserving `zed-num`'s zero-workspace-dependency Layer-0 position.

/// Stably sorts `slice` in ascending order of `key_fn(item)` across `PASSES`
/// least-significant 8-bit digits (`PASSES = 4` for `u32`, `8` for `u64`).
pub(crate) fn lsd_radix_sort<T: Copy, const PASSES: usize>(
    slice: &mut [T],
    default: T,
    key_fn: impl Fn(T) -> u64,
) {
    let n = slice.len();
    if n <= 1 {
        return;
    }
    let mut scratch = vec![default; n];
    let mut src_is_slice = true;
    for pass in 0..PASSES {
        let shift = (pass * 8) as u32;
        let mut counts = [0usize; 256];
        let (src, dst) = if src_is_slice {
            (&slice[..], &mut scratch[..])
        } else {
            (&scratch[..], &mut slice[..])
        };
        for &val in src {
            let bucket = ((key_fn(val) >> shift) & 0xff) as usize;
            counts[bucket] += 1;
        }
        if counts.contains(&n) {
            continue;
        }
        let mut sum = 0usize;
        for count in &mut counts {
            let c = *count;
            *count = sum;
            sum += c;
        }
        for &val in src {
            let bucket = ((key_fn(val) >> shift) & 0xff) as usize;
            let pos = counts[bucket];
            dst[pos] = val;
            counts[bucket] = pos + 1;
        }
        src_is_slice = !src_is_slice;
    }
    if !src_is_slice {
        slice.copy_from_slice(&scratch);
    }
}

#[cfg(test)]
mod tests {
    use super::lsd_radix_sort;

    #[test]
    fn lsd_radix_sort_handles_empty_singleton_uniform_and_odd_pass_counts() {
        let mut empty: Vec<u32> = Vec::new();
        lsd_radix_sort::<u32, 4>(&mut empty, 0, u64::from);
        assert!(empty.is_empty());

        let mut one = [42u32];
        lsd_radix_sort::<u32, 4>(&mut one, 0, u64::from);
        assert_eq!(one, [42]);

        // Only low byte differs -> 1 non-uniform pass (exercises `!src_is_slice` copy-back).
        let mut odd_pass: Vec<(u32, usize)> = (0..16usize)
            .map(|i| (0xABCD_EF00u32 | ((15 - i) as u32), i))
            .collect();
        let mut expected = odd_pass.clone();
        expected.sort_by_key(|&(k, _)| k);
        lsd_radix_sort::<(u32, usize), 4>(&mut odd_pass, (0, 0), |p| u64::from(p.0));
        assert_eq!(odd_pass, expected);

        // Full 64-bit differential parity with stability preserved across duplicate keys.
        let mut state = 0x5555_AAAA_1234_5678u64;
        let mut wide: Vec<(u64, usize)> = (0..300usize)
            .map(|i| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                let key = if (i & 7) == 0 { 0xDEAD_BEEF } else { state };
                (key, i)
            })
            .collect();
        let mut expected_wide = wide.clone();
        expected_wide.sort_by_key(|&(k, _)| k);
        lsd_radix_sort::<(u64, usize), 8>(&mut wide, (0, 0), |p| p.0);
        assert_eq!(wide, expected_wide);
    }
}
