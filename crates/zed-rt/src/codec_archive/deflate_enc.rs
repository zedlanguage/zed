//! Deterministic `O(N)` LZ77 + fixed-Huffman RFC 1951 DEFLATE encoder.

#![forbid(unsafe_code)]

use super::deflate::{DIST_BASE, DIST_EXTRA, LEN_BASE, LEN_EXTRA};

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

    fn write_bits(&mut self, val: u32, n: u32) {
        self.buf |= u64::from(val) << self.cnt;
        self.cnt += n;
        while self.cnt >= 8 {
            self.out.push((self.buf & 0xff) as u8);
            self.buf >>= 8;
            self.cnt -= 8;
        }
    }

    fn write_huff_msb(&mut self, code: u32, bits: u32) {
        let rev = code.reverse_bits() >> (32 - bits);
        self.write_bits(rev, bits);
    }

    fn write_fixed_lit(&mut self, sym: u16) {
        if sym <= 143 {
            self.write_huff_msb(0x30 + u32::from(sym), 8);
        } else if sym <= 255 {
            self.write_huff_msb(0x190 + u32::from(sym - 144), 9);
        } else if sym <= 279 {
            self.write_huff_msb(u32::from(sym - 256), 7);
        } else {
            self.write_huff_msb(0xc0 + u32::from(sym - 280), 8);
        }
    }

    fn finish(mut self) -> Vec<u8> {
        if self.cnt > 0 {
            self.out.push((self.buf & 0xff) as u8);
        }
        self.out
    }
}

fn find_len_code(len: usize) -> (u16, u32, u32) {
    for i in (0..LEN_BASE.len()).rev() {
        let base = usize::from(LEN_BASE[i]);
        if len >= base {
            return (257 + i as u16, (len - base) as u32, u32::from(LEN_EXTRA[i]));
        }
    }
    (257, 0, 0)
}

fn find_dist_code(dist: usize) -> (u32, u32, u32) {
    for i in (0..DIST_BASE.len()).rev() {
        let base = usize::from(DIST_BASE[i]);
        if dist >= base {
            return (i as u32, (dist - base) as u32, u32::from(DIST_EXTRA[i]));
        }
    }
    (0, 0, 0)
}

fn hash3(data: &[u8], i: usize) -> usize {
    ((usize::from(data[i]) << 10) ^ (usize::from(data[i + 1]) << 5) ^ usize::from(data[i + 2]))
        & 4095
}

fn find_match(data: &[u8], i: usize, head: &mut [u32; 4096], prev: &mut [u32]) -> (usize, usize) {
    if i + 3 > data.len() {
        return (0, 0);
    }
    let h = hash3(data, i);
    let mut cur = head[h];
    prev[i] = cur;
    head[h] = i as u32;
    let max_len = (data.len() - i).min(258);
    let mut best_len = 0_usize;
    let mut best_dist = 0_usize;
    let mut steps = 0_u32;
    while cur != u32::MAX && steps < 16 {
        let p = cur as usize;
        let dist = i - p;
        if dist > 32_768 {
            break;
        }
        let mut mlen = 0;
        while mlen < max_len && data[p + mlen] == data[i + mlen] {
            mlen += 1;
        }
        if mlen >= 3 && mlen > best_len {
            best_len = mlen;
            best_dist = dist;
            if best_len == max_len {
                break;
            }
        }
        cur = prev[p];
        steps += 1;
    }
    (best_len, best_dist)
}

/// Encodes `data` into a deterministic raw RFC 1951 DEFLATE stream (`O(N)` LZ77 + fixed Huffman).
#[must_use]
pub fn deflate_raw(data: &[u8]) -> Vec<u8> {
    let mut bw = BitWriter::new(data.len() / 2 + 8);
    bw.write_bits(1, 1); // BFINAL = 1
    bw.write_bits(1, 2); // BTYPE = 01 (fixed Huffman)
    let mut head = [u32::MAX; 4096];
    let mut prev = vec![u32::MAX; data.len()];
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
            for (j, slot) in prev.iter_mut().enumerate().take(end).skip(i + 1) {
                if j + 3 <= data.len() {
                    let h = hash3(data, j);
                    *slot = head[h];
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
