//! Deterministic `O(N)` LZ77 + fixed-Huffman RFC 1951 DEFLATE encoder.

#![forbid(unsafe_code)]

use super::deflate::{DIST_BASE, DIST_EXTRA, LEN_BASE, LEN_EXTRA};

pub(super) const fn make_fixed_lit_lut() -> [(u16, u8); 288] {
    let mut t = [(0_u16, 0_u8); 288];
    let mut s = 0_usize;
    while s < 288 {
        let (code, bits): (u32, u32) = if s <= 143 {
            (0x30 + s as u32, 8)
        } else if s <= 255 {
            (0x190 + (s - 144) as u32, 9)
        } else if s <= 279 {
            ((s - 256) as u32, 7)
        } else {
            (0xc0 + (s - 280) as u32, 8)
        };
        let rev = (code.reverse_bits() >> (32 - bits)) as u16;
        t[s] = (rev, bits as u8);
        s += 1;
    }
    t
}

pub(super) const fn make_len_code_lut() -> [u8; 259] {
    let mut t = [0_u8; 259];
    let mut len = 3_usize;
    while len <= 258 {
        let mut i = LEN_BASE.len();
        while i > 0 {
            i -= 1;
            if len >= LEN_BASE[i] as usize {
                t[len] = i as u8;
                break;
            }
        }
        len += 1;
    }
    t
}

pub(super) const FIXED_LIT_LUT: [(u16, u8); 288] = make_fixed_lit_lut();
pub(super) const LEN_CODE_LUT: [u8; 259] = make_len_code_lut();

struct BitWriter {
    out: Vec<u8>,
    buf: u64,
    cnt: u32,
}

impl BitWriter {
    fn new(cap: usize) -> Self {
        Self {
            out: Vec::with_capacity(cap),
            buf: 0,
            cnt: 0,
        }
    }

    #[inline]
    fn write_bits(&mut self, val: u32, n: u32) {
        self.buf |= u64::from(val) << self.cnt;
        self.cnt += n;
        if self.cnt >= 32 {
            self.out.extend_from_slice(&(self.buf as u32).to_le_bytes());
            self.buf >>= 32;
            self.cnt -= 32;
        }
    }

    #[inline]
    fn write_huff_msb(&mut self, code: u32, bits: u32) {
        let rev = code.reverse_bits() >> (32 - bits);
        self.write_bits(rev, bits);
    }

    #[inline]
    fn write_fixed_lit(&mut self, sym: u16) {
        let (rev, bits) = FIXED_LIT_LUT[usize::from(sym)];
        self.write_bits(u32::from(rev), u32::from(bits));
    }

    fn finish(mut self) -> Vec<u8> {
        while self.cnt >= 8 {
            self.out.push((self.buf & 0xff) as u8);
            self.buf >>= 8;
            self.cnt -= 8;
        }
        if self.cnt > 0 {
            self.out.push((self.buf & 0xff) as u8);
        }
        self.out
    }
}

#[inline]
fn find_len_code(len: usize) -> (u16, u32, u32) {
    let i = usize::from(LEN_CODE_LUT[len]);
    let base = usize::from(LEN_BASE[i]);
    (257 + i as u16, (len - base) as u32, u32::from(LEN_EXTRA[i]))
}

#[inline]
fn find_dist_code(dist: usize) -> (u32, u32, u32) {
    let i = if dist <= 4 {
        dist - 1
    } else {
        let d = (dist - 1) as u32;
        let bits = 31 - d.leading_zeros();
        (2 * bits + ((d >> (bits - 1)) & 1)) as usize
    };
    let base = usize::from(DIST_BASE[i]);
    (i as u32, (dist - base) as u32, u32::from(DIST_EXTRA[i]))
}

#[inline]
fn hash3(data: &[u8], i: usize) -> usize {
    ((usize::from(data[i]) << 10) ^ (usize::from(data[i + 1]) << 5) ^ usize::from(data[i + 2]))
        & 4095
}

#[inline]
fn match_len(data: &[u8], p: usize, i: usize, max_len: usize) -> usize {
    let mut mlen = 0_usize;
    let (ac, _) = data[p..p + max_len].as_chunks::<8>();
    let (bc, _) = data[i..i + max_len].as_chunks::<8>();
    for (&ca, &cb) in ac.iter().zip(bc.iter()) {
        let diff = u64::from_le_bytes(ca) ^ u64::from_le_bytes(cb);
        if diff != 0 {
            return mlen + (diff.trailing_zeros() >> 3) as usize;
        }
        mlen += 8;
    }
    while mlen < max_len && data[p + mlen] == data[i + mlen] {
        mlen += 1;
    }
    mlen
}

fn find_match(data: &[u8], i: usize, head: &mut [u32; 4096], prev: &mut [u32]) -> (usize, usize) {
    if i + 3 > data.len() {
        return (0, 0);
    }
    let mask = prev.len() - 1;
    let h = hash3(data, i);
    let mut cur = head[h];
    prev[i & mask] = cur;
    head[h] = i as u32;
    let max_len = (data.len() - i).min(258);
    let mut best_len = 2_usize;
    let mut best_dist = 0_usize;
    let mut steps = 0_u32;
    while cur != u32::MAX && steps < 16 {
        let p = cur as usize;
        if p >= i {
            break;
        }
        let dist = i - p;
        if dist > 32_768 {
            break;
        }
        if best_len < max_len && data[p + best_len] == data[i + best_len] {
            let mlen = match_len(data, p, i, max_len);
            if mlen > best_len {
                best_len = mlen;
                best_dist = dist;
                if best_len == max_len {
                    break;
                }
            }
        }
        cur = prev[p & mask];
        steps += 1;
    }
    if best_len >= 3 {
        (best_len, best_dist)
    } else {
        (0, 0)
    }
}

/// Encodes `data` into a deterministic raw RFC 1951 DEFLATE stream (`O(N)` LZ77 + fixed Huffman).
#[must_use]
pub fn deflate_raw(data: &[u8]) -> Vec<u8> {
    let mut bw = BitWriter::new(data.len() / 2 + 8);
    bw.write_bits(1, 1); // BFINAL = 1
    bw.write_bits(1, 2); // BTYPE = 01 (fixed Huffman)
    let mut head = [u32::MAX; 4096];
    let prev_len = data.len().next_power_of_two().clamp(1, 32_768);
    let mut prev = vec![u32::MAX; prev_len];
    let mask = prev_len - 1;
    let mut i = 0;
    while i < data.len() {
        let (best_len, best_dist) = find_match(data, i, &mut head, &mut prev);
        if best_len >= 3 {
            let (lsym, lex, leb) = find_len_code(best_len);
            bw.write_fixed_lit(lsym);
            if leb > 0 {
                bw.write_bits(lex, leb);
            }
            let (dsym, dex, deb) = find_dist_code(best_dist);
            bw.write_huff_msb(dsym, 5);
            if deb > 0 {
                bw.write_bits(dex, deb);
            }
            let end = (i + best_len).min(data.len());
            for j in (i + 1)..end {
                if j + 3 <= data.len() {
                    let h = hash3(data, j);
                    prev[j & mask] = head[h];
                    head[h] = j as u32;
                }
            }
            i = end;
        } else {
            bw.write_fixed_lit(u16::from(data[i]));
            i += 1;
        }
    }
    bw.write_fixed_lit(256); // EOB
    bw.finish()
}
