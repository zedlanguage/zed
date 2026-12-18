//! Pure safe-Rust RFC 1951 DEFLATE decoder (stored, fixed, and dynamic Huffman +
//! LZ77) and deterministic `O(N)` LZ77 + fixed-Huffman encoder.

#![forbid(unsafe_code)]

use std::sync::LazyLock;

use super::limits::{ArchiveError, ArchiveLimits};

const LAYER: &str = "deflate";
const MAX_BITS: usize = 15;
const CL_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];
pub(crate) const LEN_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
pub(crate) const LEN_EXTRA: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
pub(crate) const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
pub(crate) const DIST_EXTRA: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

pub(super) struct BitReader<'a> {
    data: &'a [u8],
    byte_pos: usize,
    bit_buf: u64,
    bit_cnt: u32,
}

impl<'a> BitReader<'a> {
    pub(super) const fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            byte_pos: 0,
            bit_buf: 0,
            bit_cnt: 0,
        }
    }

    #[inline]
    fn refill(&mut self) {
        if self.bit_cnt <= 32 && self.byte_pos + 4 <= self.data.len() {
            let p = self.byte_pos;
            let word = u32::from_le_bytes([
                self.data[p],
                self.data[p + 1],
                self.data[p + 2],
                self.data[p + 3],
            ]);
            self.bit_buf |= u64::from(word) << self.bit_cnt;
            self.byte_pos += 4;
            self.bit_cnt += 32;
        }
        while self.bit_cnt <= 56 && self.byte_pos < self.data.len() {
            self.bit_buf |= u64::from(self.data[self.byte_pos]) << self.bit_cnt;
            self.byte_pos += 1;
            self.bit_cnt += 8;
        }
    }

    fn read_bits(&mut self, n: u32) -> Result<u32, ArchiveError> {
        if n == 0 {
            return Ok(0);
        }
        if self.bit_cnt < n {
            self.refill();
            if self.bit_cnt < n {
                return Err(ArchiveError::Truncated {
                    layer: LAYER,
                    at: self.byte_pos as u64,
                });
            }
        }
        let val = (self.bit_buf & ((1_u64 << n) - 1)) as u32;
        self.bit_buf >>= n;
        self.bit_cnt -= n;
        Ok(val)
    }

    fn align_byte(&mut self) {
        let drop_bits = self.bit_cnt & 7;
        self.bit_buf >>= drop_bits;
        self.bit_cnt -= drop_bits;
    }

    fn read_aligned_bytes(&mut self, len: usize) -> Result<Vec<u8>, ArchiveError> {
        self.align_byte();
        let mut out = Vec::with_capacity(len);
        while out.len() < len && self.bit_cnt >= 8 {
            out.push((self.bit_buf & 0xff) as u8);
            self.bit_buf >>= 8;
            self.bit_cnt -= 8;
        }
        let need = len - out.len();
        if need > 0 {
            let end = self.byte_pos.saturating_add(need);
            let slice = self
                .data
                .get(self.byte_pos..end)
                .ok_or(ArchiveError::Truncated {
                    layer: LAYER,
                    at: self.byte_pos as u64,
                })?;
            out.extend_from_slice(slice);
            self.byte_pos = end;
        }
        Ok(out)
    }

    const fn bytes_consumed(&self) -> usize {
        self.byte_pos - (self.bit_cnt / 8) as usize
    }
}

const FAST_BITS: usize = 9;
const FAST_SIZE: usize = 1 << FAST_BITS;
const FAST_MASK: u64 = (FAST_SIZE - 1) as u64;

pub(super) struct HuffTable {
    counts: [u16; MAX_BITS + 1],
    symbols: Vec<u16>,
    fast: [u16; FAST_SIZE],
}

impl HuffTable {
    pub(super) fn from_lengths(lengths: &[u8]) -> Result<Self, ArchiveError> {
        let mut counts = [0_u16; MAX_BITS + 1];
        for &l in lengths {
            let lu = usize::from(l);
            if lu > 0 {
                counts[lu] = counts[lu].saturating_add(1);
            }
        }
        let mut left: i32 = 1;
        for &c in &counts[1..] {
            left = (left << 1) - i32::from(c);
            if left < 0 {
                return Err(ArchiveError::CorruptData {
                    layer: LAYER,
                    at: 0,
                    why: "oversubscribed huffman tree",
                });
            }
        }
        Ok(Self::build_table(counts, lengths))
    }

    fn build_table(counts: [u16; MAX_BITS + 1], lengths: &[u8]) -> Self {
        let mut offsets = [0_usize; MAX_BITS + 1];
        let mut total = 0_usize;
        for b in 1..=MAX_BITS {
            offsets[b] = total;
            total += usize::from(counts[b]);
        }
        let mut symbols = vec![0_u16; total];
        for (sym, &l) in lengths.iter().enumerate() {
            let lu = usize::from(l);
            if lu > 0 {
                symbols[offsets[lu]] = sym as u16;
                offsets[lu] += 1;
            }
        }
        let mut fast = [0_u16; FAST_SIZE];
        let mut code = 0_u32;
        let mut idx = 0_usize;
        for (len, &cnt) in counts.iter().enumerate().take(FAST_BITS + 1).skip(1) {
            let c = usize::from(cnt);
            for _ in 0..c {
                let sym = symbols[idx];
                idx += 1;
                let rev = (code.reverse_bits() >> (32 - len)) as usize;
                let entry = ((len as u16) << 12) | sym;
                let step = 1_usize << len;
                let mut pos = rev;
                while pos < FAST_SIZE {
                    fast[pos] = entry;
                    pos += step;
                }
                code += 1;
            }
            code <<= 1;
        }
        Self {
            counts,
            symbols,
            fast,
        }
    }

    #[inline]
    pub(super) fn decode(&self, br: &mut BitReader<'_>) -> Result<u16, ArchiveError> {
        if br.bit_cnt < FAST_BITS as u32 {
            br.refill();
        }
        let entry = self.fast[(br.bit_buf & FAST_MASK) as usize];
        if entry != 0 {
            let len = u32::from(entry >> 12);
            if br.bit_cnt >= len {
                br.bit_buf >>= len;
                br.bit_cnt -= len;
                return Ok(entry & 0x0fff);
            }
        }
        let mut code: i32 = 0;
        let mut first: i32 = 0;
        let mut index: usize = 0;
        for len in 1..=MAX_BITS {
            code |= br.read_bits(1)? as i32;
            let count = i32::from(self.counts[len]);
            if code - count < first {
                return self
                    .symbols
                    .get(index + (code - first) as usize)
                    .copied()
                    .ok_or(ArchiveError::CorruptData {
                        layer: LAYER,
                        at: br.byte_pos as u64,
                        why: "invalid huffman symbol",
                    });
            }
            index += count as usize;
            first = (first + count) << 1;
            code <<= 1;
        }
        Err(ArchiveError::CorruptData {
            layer: LAYER,
            at: br.byte_pos as u64,
            why: "unmatched huffman code",
        })
    }
}

static FIXED_TABLES: LazyLock<(HuffTable, HuffTable)> = LazyLock::new(build_fixed_tables);

fn build_fixed_tables() -> (HuffTable, HuffTable) {
    let mut ll = [0_u8; 288];
    ll[..144].fill(8);
    ll[144..256].fill(9);
    ll[256..280].fill(7);
    ll[280..288].fill(8);
    let mut ll_counts = [0_u16; MAX_BITS + 1];
    ll_counts[7] = 24;
    ll_counts[8] = 152;
    ll_counts[9] = 112;
    let dist = [5_u8; 32];
    let mut d_counts = [0_u16; MAX_BITS + 1];
    d_counts[5] = 32;
    (
        HuffTable::build_table(ll_counts, &ll),
        HuffTable::build_table(d_counts, &dist),
    )
}

fn decode_dynamic_tables(br: &mut BitReader<'_>) -> Result<(HuffTable, HuffTable), ArchiveError> {
    let hlit = br.read_bits(5)? as usize + 257;
    let hdist = br.read_bits(5)? as usize + 1;
    let hclen = br.read_bits(4)? as usize + 4;
    if hlit > 286 || hdist > 30 {
        return Err(ArchiveError::CorruptData {
            layer: LAYER,
            at: br.byte_pos as u64,
            why: "dynamic table count out of range",
        });
    }
    let mut cl_lens = [0_u8; 19];
    for &idx in &CL_ORDER[..hclen] {
        cl_lens[idx] = br.read_bits(3)? as u8;
    }
    let cl_table = HuffTable::from_lengths(&cl_lens)?;
    let total = hlit + hdist;
    let mut lengths = Vec::with_capacity(total);
    while lengths.len() < total {
        let sym = cl_table.decode(br)?;
        match sym {
            0..=15 => lengths.push(sym as u8),
            16 => {
                let prev = *lengths.last().ok_or(ArchiveError::CorruptData {
                    layer: LAYER,
                    at: br.byte_pos as u64,
                    why: "repeat without previous length",
                })?;
                let rep = br.read_bits(2)? as usize + 3;
                if lengths.len() + rep > total {
                    return Err(ArchiveError::CorruptData {
                        layer: LAYER,
                        at: br.byte_pos as u64,
                        why: "length table overflow",
                    });
                }
                lengths.resize(lengths.len() + rep, prev);
            }
            _ => {
                let rep = if sym == 17 {
                    br.read_bits(3)? as usize + 3
                } else {
                    br.read_bits(7)? as usize + 11
                };
                if lengths.len() + rep > total {
                    return Err(ArchiveError::corrupt(
                        LAYER,
                        br.byte_pos as u64,
                        "zero-run length overflow",
                    ));
                }
                lengths.resize(lengths.len() + rep, 0);
            }
        }
    }
    Ok((
        HuffTable::from_lengths(&lengths[..hlit])?,
        HuffTable::from_lengths(&lengths[hlit..])?,
    ))
}

fn inflate_huffman_block(
    br: &mut BitReader<'_>,
    ll: &HuffTable,
    dt: &HuffTable,
    out: &mut Vec<u8>,
    compressed_len: u64,
    limits: &ArchiveLimits,
) -> Result<(), ArchiveError> {
    loop {
        let sym = ll.decode(br)?;
        if sym < 256 {
            limits.check_output(LAYER, compressed_len, out.len() as u64 + 1)?;
            out.push(sym as u8);
        } else if sym == 256 {
            return Ok(());
        } else {
            let lidx = usize::from(sym - 257);
            if lidx >= LEN_BASE.len() {
                return Err(ArchiveError::CorruptData {
                    layer: LAYER,
                    at: br.byte_pos as u64,
                    why: "invalid length symbol",
                });
            }
            let length =
                usize::from(LEN_BASE[lidx]) + br.read_bits(u32::from(LEN_EXTRA[lidx]))? as usize;
            let didx = usize::from(dt.decode(br)?);
            if didx >= DIST_BASE.len() {
                return Err(ArchiveError::CorruptData {
                    layer: LAYER,
                    at: br.byte_pos as u64,
                    why: "invalid distance symbol",
                });
            }
            let dist =
                usize::from(DIST_BASE[didx]) + br.read_bits(u32::from(DIST_EXTRA[didx]))? as usize;
            if dist == 0 || dist > out.len() {
                return Err(ArchiveError::CorruptData {
                    layer: LAYER,
                    at: br.byte_pos as u64,
                    why: "back-reference distance exceeds output",
                });
            }
            limits.check_output(LAYER, compressed_len, (out.len() + length) as u64)?;
            if dist == 1 {
                let b = out[out.len() - 1];
                out.resize(out.len() + length, b);
            } else if dist >= length {
                let start = out.len() - dist;
                out.extend_from_within(start..start + length);
            } else {
                let mut rem = length;
                while rem > 0 {
                    let take = rem.min(dist);
                    let start = out.len() - dist;
                    out.extend_from_within(start..start + take);
                    rem -= take;
                }
            }
        }
    }
}

/// Inflates a raw RFC 1951 DEFLATE stream, returning `(output, bytes_consumed)`.
pub fn inflate_raw_with_consumed(
    data: &[u8],
    limits: &ArchiveLimits,
) -> Result<(Vec<u8>, usize), ArchiveError> {
    let mut br = BitReader::new(data);
    let init_cap = data
        .len()
        .saturating_mul(2)
        .min(64 * 1024)
        .min(limits.max_uncompressed_bytes as usize);
    let mut out = Vec::with_capacity(init_cap);
    let clen = data.len() as u64;
    loop {
        let bfinal = br.read_bits(1)?;
        let btype = br.read_bits(2)?;
        match btype {
            0 => {
                let hdr = br.read_aligned_bytes(4)?;
                let len = u16::from_le_bytes([hdr[0], hdr[1]]);
                let nlen = u16::from_le_bytes([hdr[2], hdr[3]]);
                if len != !nlen {
                    return Err(ArchiveError::CorruptData {
                        layer: LAYER,
                        at: br.byte_pos as u64,
                        why: "stored block LEN/NLEN mismatch",
                    });
                }
                limits.check_output(LAYER, clen, (out.len() + usize::from(len)) as u64)?;
                let raw = br.read_aligned_bytes(usize::from(len))?;
                out.extend_from_slice(&raw);
            }
            1 => {
                let (ll, dt) = &*FIXED_TABLES;
                inflate_huffman_block(&mut br, ll, dt, &mut out, clen, limits)?;
            }
            2 => {
                let (ll, dt) = decode_dynamic_tables(&mut br)?;
                inflate_huffman_block(&mut br, &ll, &dt, &mut out, clen, limits)?;
            }
            _ => {
                return Err(ArchiveError::CorruptData {
                    layer: LAYER,
                    at: br.byte_pos as u64,
                    why: "reserved deflate block type 3",
                });
            }
        }
        if bfinal == 1 {
            break;
        }
    }
    Ok((out, br.bytes_consumed()))
}

/// Inflates a raw RFC 1951 DEFLATE byte stream under `limits`.
pub fn inflate_raw(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<u8>, ArchiveError> {
    let (out, _) = inflate_raw_with_consumed(data, limits)?;
    Ok(out)
}

pub use super::deflate_enc::deflate_raw;
