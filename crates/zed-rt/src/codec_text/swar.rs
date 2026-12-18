//! Safe-Rust 8-byte `u64` SWAR scanners for text codecs (`#![forbid(unsafe_code)]`).
//!
//! Uses `u64::from_le_bytes` so byte-0 always occupies the least-significant byte on
//! every target endianness and `trailing_zeros() >> 3` directly yields the first match.

#![forbid(unsafe_code)]

const LO: u64 = 0x0101_0101_0101_0101;
const HI: u64 = 0x8080_8080_8080_8080;

#[inline]
const fn splat(b: u8) -> u64 {
    (b as u64).wrapping_mul(LO)
}

#[inline]
const fn has_zero(x: u64) -> u64 {
    x.wrapping_sub(LO) & !x & HI
}

#[inline]
fn first_hit(mask: u64) -> usize {
    (mask.trailing_zeros() >> 3) as usize
}

/// Finds the first occurrence of `b0` in `hay`.
#[inline]
pub(crate) fn find_byte(hay: &[u8], b0: u8) -> Option<usize> {
    let m0 = splat(b0);
    let mut i = 0usize;
    let (chunks, rem) = hay.as_chunks::<8>();
    for &chunk in chunks {
        let w = u64::from_le_bytes(chunk);
        let hit = has_zero(w ^ m0);
        if hit != 0 {
            return Some(i + first_hit(hit));
        }
        i += 8;
    }
    for (j, &b) in rem.iter().enumerate() {
        if b == b0 {
            return Some(i + j);
        }
    }
    None
}

/// Finds the first occurrence of `b0` or `b1` in `hay`.
#[inline]
pub(crate) fn find_byte2(hay: &[u8], b0: u8, b1: u8) -> Option<usize> {
    let (m0, m1) = (splat(b0), splat(b1));
    let mut i = 0usize;
    let (chunks, rem) = hay.as_chunks::<8>();
    for &chunk in chunks {
        let w = u64::from_le_bytes(chunk);
        let hit = has_zero(w ^ m0) | has_zero(w ^ m1);
        if hit != 0 {
            return Some(i + first_hit(hit));
        }
        i += 8;
    }
    for (j, &b) in rem.iter().enumerate() {
        if b == b0 || b == b1 {
            return Some(i + j);
        }
    }
    None
}

/// Finds the first occurrence of `b0`, `b1`, or `b2` in `hay`.
#[inline]
pub(crate) fn find_byte3(hay: &[u8], b0: u8, b1: u8, b2: u8) -> Option<usize> {
    let (m0, m1, m2) = (splat(b0), splat(b1), splat(b2));
    let mut i = 0usize;
    let (chunks, rem) = hay.as_chunks::<8>();
    for &chunk in chunks {
        let w = u64::from_le_bytes(chunk);
        let hit = has_zero(w ^ m0) | has_zero(w ^ m1) | has_zero(w ^ m2);
        if hit != 0 {
            return Some(i + first_hit(hit));
        }
        i += 8;
    }
    for (j, &b) in rem.iter().enumerate() {
        if b == b0 || b == b1 || b == b2 {
            return Some(i + j);
        }
    }
    None
}

/// Finds the first occurrence of `b0`, `b1`, `b2`, or `b3` in `hay`.
#[inline]
pub(crate) fn find_byte4(hay: &[u8], b0: u8, b1: u8, b2: u8, b3: u8) -> Option<usize> {
    let (m0, m1, m2, m3) = (splat(b0), splat(b1), splat(b2), splat(b3));
    let mut i = 0usize;
    let (chunks, rem) = hay.as_chunks::<8>();
    for &chunk in chunks {
        let w = u64::from_le_bytes(chunk);
        let hit = has_zero(w ^ m0) | has_zero(w ^ m1) | has_zero(w ^ m2) | has_zero(w ^ m3);
        if hit != 0 {
            return Some(i + first_hit(hit));
        }
        i += 8;
    }
    for (j, &b) in rem.iter().enumerate() {
        if b == b0 || b == b1 || b == b2 || b == b3 {
            return Some(i + j);
        }
    }
    None
}

/// Length of the leading ASCII (`< 0x80`) prefix containing none of `b0`, `b1`.
#[inline]
pub(crate) fn ascii_span_excluding2(hay: &[u8], b0: u8, b1: u8) -> usize {
    let (m0, m1) = (splat(b0), splat(b1));
    let mut i = 0usize;
    let (chunks, rem) = hay.as_chunks::<8>();
    for &chunk in chunks {
        let w = u64::from_le_bytes(chunk);
        let hit = (w & HI) | has_zero(w ^ m0) | has_zero(w ^ m1);
        if hit != 0 {
            return i + first_hit(hit);
        }
        i += 8;
    }
    for (j, &b) in rem.iter().enumerate() {
        if b >= 0x80 || b == b0 || b == b1 {
            return i + j;
        }
    }
    hay.len()
}

/// Length of the leading ASCII (`< 0x80`) prefix containing none of `b0`, `b1`, `b2`.
#[inline]
pub(crate) fn ascii_span_excluding3(hay: &[u8], b0: u8, b1: u8, b2: u8) -> usize {
    let (m0, m1, m2) = (splat(b0), splat(b1), splat(b2));
    let mut i = 0usize;
    let (chunks, rem) = hay.as_chunks::<8>();
    for &chunk in chunks {
        let w = u64::from_le_bytes(chunk);
        let hit = (w & HI) | has_zero(w ^ m0) | has_zero(w ^ m1) | has_zero(w ^ m2);
        if hit != 0 {
            return i + first_hit(hit);
        }
        i += 8;
    }
    for (j, &b) in rem.iter().enumerate() {
        if b >= 0x80 || b == b0 || b == b1 || b == b2 {
            return i + j;
        }
    }
    hay.len()
}

/// Length of the leading ASCII (`< 0x80`) prefix containing none of `b0`, `b1`, `b2`, `b3`.
#[inline]
pub(crate) fn ascii_span_excluding4(hay: &[u8], b0: u8, b1: u8, b2: u8, b3: u8) -> usize {
    let (m0, m1, m2, m3) = (splat(b0), splat(b1), splat(b2), splat(b3));
    let mut i = 0usize;
    let (chunks, rem) = hay.as_chunks::<8>();
    for &chunk in chunks {
        let w = u64::from_le_bytes(chunk);
        let hit =
            (w & HI) | has_zero(w ^ m0) | has_zero(w ^ m1) | has_zero(w ^ m2) | has_zero(w ^ m3);
        if hit != 0 {
            return i + first_hit(hit);
        }
        i += 8;
    }
    for (j, &b) in rem.iter().enumerate() {
        if b >= 0x80 || b == b0 || b == b1 || b == b2 || b == b3 {
            return i + j;
        }
    }
    hay.len()
}

/// Length of the leading printable ASCII (`0x20..=0x7E`) prefix containing no `\\`.
#[inline]
pub(crate) fn printable_ascii_no_bs_span(hay: &[u8]) -> usize {
    let m_sp = splat(0x20);
    let m_del = splat(0x7F);
    let m_bs = splat(b'\\');
    let mut i = 0usize;
    let (chunks, rem) = hay.as_chunks::<8>();
    for &chunk in chunks {
        let w = u64::from_le_bytes(chunk);
        let non_ascii = w & HI;
        let below_sp = (!((w | HI).wrapping_sub(m_sp))) & HI;
        let hit = non_ascii | below_sp | has_zero(w ^ m_del) | has_zero(w ^ m_bs);
        if hit != 0 {
            return i + first_hit(hit);
        }
        i += 8;
    }
    for (j, &b) in rem.iter().enumerate() {
        if !(0x20..=0x7E).contains(&b) || b == b'\\' {
            return i + j;
        }
    }
    hay.len()
}
