//! Canonical RAR5 v5.0 LZSS + Huffman block encoder.

#![forbid(unsafe_code)]

use super::RAR5_BC;

pub(crate) struct RarBitWriter {
    out: Vec<u8>,
    cur: u8,
    bits: u32,
}

impl RarBitWriter {
    pub(crate) const fn new() -> Self {
        Self {
            out: Vec::new(),
            cur: 0,
            bits: 0,
        }
    }

    pub(crate) fn write_bits(&mut self, val: u32, n: u32) {
        for shift in (0..n).rev() {
            self.cur = (self.cur << 1) | (((val >> shift) & 1) as u8);
            self.bits += 1;
            if self.bits == 8 {
                self.out.push(self.cur);
                self.cur = 0;
                self.bits = 0;
            }
        }
    }

    pub(crate) fn finish(mut self) -> (Vec<u8>, u8) {
        let last_bits = if self.bits == 0 {
            8
        } else {
            let used = self.bits as u8;
            self.out.push(self.cur << (8 - self.bits));
            used
        };
        (self.out, last_bits)
    }
}

fn write_zero_run(bw: &mut RarBitWriter, mut count: usize) {
    // BC canonical codes: sym 0 -> 0b00, sym 8 -> 0b01, sym 9 -> 0b10, sym 18 -> 0b11.
    while count > 0 {
        let take = count.min(10);
        bw.write_bits(0b11, 2);
        bw.write_bits((take - 3) as u32, 3);
        count -= take;
    }
}

fn write_fixed_rar5_tables(bw: &mut RarBitWriter) {
    for i in 0..RAR5_BC {
        bw.write_bits(
            if i == 0 || i == 8 || i == 9 || i == 18 {
                2
            } else {
                0
            },
            4,
        );
    }
    for _ in 0..256 {
        bw.write_bits(0b10, 2);
    }
    write_zero_run(bw, 6);
    for _ in 0..8 {
        bw.write_bits(0b10, 2);
    }
    write_zero_run(bw, 36);
    for _ in 0..16 {
        bw.write_bits(0b01, 2);
    }
    write_zero_run(bw, 48);
    for _ in 0..16 {
        bw.write_bits(0b01, 2);
    }
    write_zero_run(bw, 44);
}

/// Encodes `raw` into canonical RAR5 v5.0 LZSS + Huffman blocks (`<= 16 KiB` each).
///
/// Match distances are bounded to `1..=16` (`<= 0x100`), so the RAR5 far-distance
/// length bonus is identically zero for all emitted matches.
pub(crate) fn rar5_compress_lzss(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let chunk_size = 16_384_usize;
    let mut off = 0_usize;
    let mut first = true;
    while off < raw.len() || first {
        let end = (off + chunk_size).min(raw.len());
        let is_last = end >= raw.len();
        let mut bw = RarBitWriter::new();
        if first {
            write_fixed_rar5_tables(&mut bw);
        }
        encode_chunk_symbols(raw, off, end, &mut bw);
        let (body, last_bits) = bw.finish();
        append_rar5_block(&body, last_bits, is_last, first, &mut out);
        off = end;
        first = false;
    }
    out
}

fn encode_chunk_symbols(raw: &[u8], off: usize, end: usize, bw: &mut RarBitWriter) {
    let mut i = off;
    while i < end {
        let (mut best_len, mut best_dist) = (0_usize, 0_usize);
        let max_l = (end - i).min(9);
        for d in 1..=i.min(16) {
            let mut m = 0;
            while m < max_l && raw[i - d + m] == raw[i + m] {
                m += 1;
            }
            if m >= 3 && m > best_len {
                best_len = m;
                best_dist = d;
            }
        }
        if best_len >= 3 {
            bw.write_bits((256 + best_len - 2) as u32, 9);
            let d0 = best_dist - 1;
            if d0 < 4 {
                bw.write_bits(d0 as u32, 8);
            } else {
                let msb = (usize::BITS - 1 - d0.leading_zeros()) as usize;
                let dslot = (msb << 1) + ((d0 >> (msb - 1)) & 1);
                let dbits = (msb - 1) as u32;
                let base = (2 | (dslot & 1)) << dbits;
                bw.write_bits(dslot as u32, 8);
                bw.write_bits((d0 - base) as u32, dbits);
            }
            i += best_len;
        } else {
            bw.write_bits(u32::from(raw[i]), 9);
            i += 1;
        }
    }
}

fn append_rar5_block(body: &[u8], last_bits: u8, is_last: bool, first: bool, out: &mut Vec<u8>) {
    let bsize = body.len();
    let byte_count = if bsize <= 0xff { 1 } else { 2 };
    let flags = ((last_bits - 1) & 7)
        | (((byte_count - 1) as u8) << 3)
        | if is_last { 0x40 } else { 0 }
        | if first { 0x80 } else { 0 };
    let mut csum = 0x5a_u8 ^ flags;
    let hdr_start = out.len();
    out.push(flags);
    out.push(0);
    for k in 0..byte_count {
        let b = ((bsize >> (k * 8)) & 0xff) as u8;
        csum ^= b;
        out.push(b);
    }
    out[hdr_start + 1] = csum;
    out.extend_from_slice(body);
}
