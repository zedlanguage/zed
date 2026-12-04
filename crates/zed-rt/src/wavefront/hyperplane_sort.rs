//! `O(volume)` odometer wave-key generation, direct counting sort, and stable
//! 8-bit LSD radix sort for [`crate::wavefront::HyperplanePlan`] (`R5-03/ddg-rt-wave`).
//!
//! Guarantees zero empty-hyperplane scans even when hyperplane span `w_max - w_min`
//! vastly exceeds box volume `V`.

#![forbid(unsafe_code)]

use std::ops::Range;

use crate::wavefront::WavefrontError;

/// Computes box volume `prod(dims)` and row-major linear strides, failing closed
/// on `usize` overflow.
pub(super) fn compute_volume_and_strides(
    dims: &[usize],
) -> Result<(usize, Vec<usize>), WavefrontError> {
    let mut strides = vec![1usize; dims.len()];
    let mut acc = 1usize;
    for axis in (0..dims.len()).rev() {
        strides[axis] = acc;
        acc = acc
            .checked_mul(dims[axis])
            .ok_or(WavefrontError::HyperplaneOverflow)?;
    }
    Ok((acc, strides))
}

/// Decodes a flat row-major index into `out` using precomputed `strides`.
#[inline]
pub(super) fn decode_with_strides(mut rem: usize, strides: &[usize], out: &mut [usize]) {
    for (slot, &stride) in out.iter_mut().zip(strides.iter()) {
        *slot = rem / stride;
        rem %= stride;
    }
}

/// Builds occupied-only `(wave_val, range)` slices and flat-index order in `O(volume)`
/// time via single-pass counting sort when `w_span <= 2 * volume` and stable 8-bit
/// LSD radix sort otherwise.
pub(super) fn build_occupied_waves(
    dims: &[usize],
    normal: &[i64],
    volume: usize,
    w_min: i64,
    w_span: u64,
) -> (Vec<(i64, Range<usize>)>, Vec<usize>) {
    if w_span <= (volume as u64).saturating_mul(2) {
        build_counting_slices(dims, normal, volume, w_min, w_span as usize)
    } else {
        build_radix_slices(dims, normal, volume, w_min, w_span)
    }
}

fn fill_odometer_keys(dims: &[usize], normal: &[i64], volume: usize, w_min: i64) -> Vec<u64> {
    let d = dims.len();
    let mut coords = vec![0usize; d];
    let mut keys = Vec::with_capacity(volume);
    let mut cur_w = 0i128;
    let w_min_128 = i128::from(w_min);
    for _ in 0..volume {
        keys.push((cur_w - w_min_128) as u64);
        for axis in (0..d).rev() {
            if coords[axis] + 1 < dims[axis] {
                coords[axis] += 1;
                cur_w += i128::from(normal[axis]);
                break;
            }
            cur_w -= i128::from(normal[axis]) * (coords[axis] as i128);
            coords[axis] = 0;
        }
    }
    keys
}

fn build_counting_slices(
    dims: &[usize],
    normal: &[i64],
    volume: usize,
    w_min: i64,
    w_span: usize,
) -> (Vec<(i64, Range<usize>)>, Vec<usize>) {
    let keys = fill_odometer_keys(dims, normal, volume, w_min);
    let mut counts = vec![0usize; w_span + 1];
    for &k in &keys {
        counts[k as usize] += 1;
    }
    let mut waves = Vec::new();
    let mut offsets = vec![0usize; w_span + 1];
    let mut cursor = 0usize;
    for (bucket, &cnt) in counts.iter().enumerate() {
        offsets[bucket] = cursor;
        if cnt > 0 {
            let w_val = (i128::from(w_min) + bucket as i128) as i64;
            waves.push((w_val, cursor..cursor + cnt));
            cursor += cnt;
        }
    }
    let mut order = vec![0usize; volume];
    for (flat_idx, &k) in keys.iter().enumerate() {
        let pos = offsets[k as usize];
        order[pos] = flat_idx;
        offsets[k as usize] = pos + 1;
    }
    (waves, order)
}

fn build_radix_slices(
    dims: &[usize],
    normal: &[i64],
    volume: usize,
    w_min: i64,
    w_span: u64,
) -> (Vec<(i64, Range<usize>)>, Vec<usize>) {
    let keys = fill_odometer_keys(dims, normal, volume, w_min);
    let mut items: Vec<(u64, usize)> = keys.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
    let mut scratch = vec![(0u64, 0usize); volume];
    let mut shift = 0u32;
    while shift < 64 && (w_span >> shift) != 0 {
        let mut counts = [0usize; 256];
        for &(k, _) in &items {
            counts[((k >> shift) & 0xFF) as usize] += 1;
        }
        let mut pos = [0usize; 256];
        let mut acc = 0usize;
        for b in 0..256 {
            pos[b] = acc;
            acc += counts[b];
        }
        for &(k, idx) in &items {
            let bucket = ((k >> shift) & 0xFF) as usize;
            scratch[pos[bucket]] = (k, idx);
            pos[bucket] += 1;
        }
        std::mem::swap(&mut items, &mut scratch);
        shift += 8;
    }
    group_sorted_waves(&items, w_min)
}

fn group_sorted_waves(
    items: &[(u64, usize)],
    w_min: i64,
) -> (Vec<(i64, Range<usize>)>, Vec<usize>) {
    let mut waves = Vec::new();
    let mut order = Vec::with_capacity(items.len());
    let mut start = 0usize;
    while start < items.len() {
        let key = items[start].0;
        let mut end = start;
        while end < items.len() && items[end].0 == key {
            order.push(items[end].1);
            end += 1;
        }
        let w_val = (i128::from(w_min) + i128::from(key)) as i64;
        waves.push((w_val, start..end));
        start = end;
    }
    (waves, order)
}
