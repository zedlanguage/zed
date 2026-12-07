//! Pure safe-Rust RAR5 v5.0 LZSS + canonical Huffman block decoder and encoder.

#![forbid(unsafe_code)]

use super::limits::{ArchiveError, ArchiveLimits};

const LAYER: &str = "rar";
const RAR5_NC: usize = 306;
const RAR5_DC: usize = 64;
const RAR5_LDC: usize = 16;
const RAR5_RC: usize = 44;
const RAR5_BC: usize = 20;

pub(super) struct RarBits<'a> {
    data: &'a [u8],
    bit_pos: usize,
}

impl<'a> RarBits<'a> {
    pub(super) const fn new(data: &'a [u8]) -> Self {
        Self { data, bit_pos: 0 }
    }

    fn read_bits(&mut self, n: u32) -> Result<u32, ArchiveError> {
        let mut acc = 0_u32;
        for _ in 0..n {
            let byte_i = self.bit_pos >> 3;
            let bit_i = 7 - (self.bit_pos & 7);
            let b = *self.data.get(byte_i).ok_or(ArchiveError::Truncated {
                layer: LAYER,
                at: byte_i as u64,
            })?;
            acc = (acc << 1) | u32::from((b >> bit_i) & 1);
            self.bit_pos += 1;
        }
        Ok(acc)
    }

    fn align_byte(&mut self) {
        let rem = self.bit_pos & 7;
        if rem != 0 {
            self.bit_pos += 8 - rem;
        }
    }
}

fn rar5_corrupt(at: usize, why: &'static str) -> ArchiveError {
    ArchiveError::corrupt(LAYER, at as u64, why)
}

pub(super) struct RarHuff {
    counts: [u16; 16],
    symbols: Vec<u16>,
}

impl RarHuff {
    pub(super) fn from_lengths(lengths: &[u8]) -> Result<Self, ArchiveError> {
        let mut counts = [0_u16; 16];
        for &l in lengths {
            if l > 15 {
                return Err(rar5_corrupt(0, "RAR5 huffman code length > 15"));
            }
            if l > 0 {
                counts[usize::from(l)] += 1;
            }
        }
        let mut kraft = 0_u32;
        let mut offsets = [0_usize; 16];
        let mut total = 0_usize;
        for b in 1..16 {
            kraft = kraft.saturating_add(u32::from(counts[b]) << (15 - b));
            offsets[b] = total;
            total += usize::from(counts[b]);
        }
        if kraft > (1_u32 << 15) {
            return Err(rar5_corrupt(0, "oversubscribed RAR5 huffman tree"));
        }
        let mut symbols = vec![0_u16; total];
        for (sym, &l) in lengths.iter().enumerate() {
            if l > 0 {
                symbols[offsets[usize::from(l)]] = sym as u16;
                offsets[usize::from(l)] += 1;
            }
        }
        Ok(Self { counts, symbols })
    }

    pub(super) fn decode(&self, br: &mut RarBits<'_>) -> Result<u16, ArchiveError> {
        let mut code = 0_i32;
        let mut first = 0_i32;
        let mut idx = 0_usize;
        for len in 1..16 {
            code |= br.read_bits(1)? as i32;
            let cnt = i32::from(self.counts[len]);
            if code - cnt < first {
                return self
                    .symbols
                    .get(idx + (code - first) as usize)
                    .copied()
                    .ok_or(ArchiveError::CorruptData {
                        layer: LAYER,
                        at: (br.bit_pos >> 3) as u64,
                        why: "invalid RAR5 huffman symbol",
                    });
            }
            idx += cnt as usize;
            first = (first + cnt) << 1;
            code <<= 1;
        }
        Err(rar5_corrupt(br.bit_pos >> 3, "unmatched RAR5 huffman code"))
    }
}

struct RarTables {
    nc: RarHuff,
    dc: RarHuff,
    ldc: RarHuff,
    rc: RarHuff,
}

fn read_rar5_tables(br: &mut RarBits<'_>) -> Result<RarTables, ArchiveError> {
    let mut bc_lens = [0_u8; RAR5_BC];
    let mut i = 0_usize;
    while i < RAR5_BC {
        let len = br.read_bits(4)? as u8;
        if len == 15 {
            let zcnt = br.read_bits(4)? as usize;
            if zcnt == 0 {
                bc_lens[i] = 15;
                i += 1;
            } else {
                let end = (i + zcnt + 2).min(RAR5_BC);
                bc_lens[i..end].fill(0);
                i = end;
            }
        } else {
            bc_lens[i] = len;
            i += 1;
        }
    }
    let bc = RarHuff::from_lengths(&bc_lens)?;
    let total = RAR5_NC + RAR5_DC + RAR5_LDC + RAR5_RC;
    let mut all_lens = Vec::with_capacity(total);
    while all_lens.len() < total {
        let sym = bc.decode(br)?;
        match sym {
            0..=15 => all_lens.push(sym as u8),
            16 | 17 => {
                let Some(&prev) = all_lens.last() else {
                    return Err(rar5_corrupt(
                        br.bit_pos >> 3,
                        "RAR5 repeat without previous length",
                    ));
                };
                let rep = if sym == 16 {
                    br.read_bits(3)? as usize + 3
                } else {
                    br.read_bits(7)? as usize + 11
                };
                let end = (all_lens.len() + rep).min(total);
                all_lens.resize(end, prev);
            }
            _ => {
                let rep = if sym == 18 {
                    br.read_bits(3)? as usize + 3
                } else {
                    br.read_bits(7)? as usize + 11
                };
                let end = (all_lens.len() + rep).min(total);
                all_lens.resize(end, 0);
            }
        }
    }
    Ok(RarTables {
        nc: RarHuff::from_lengths(&all_lens[..RAR5_NC])?,
        dc: RarHuff::from_lengths(&all_lens[RAR5_NC..RAR5_NC + RAR5_DC])?,
        ldc: RarHuff::from_lengths(&all_lens[RAR5_NC + RAR5_DC..RAR5_NC + RAR5_DC + RAR5_LDC])?,
        rc: RarHuff::from_lengths(&all_lens[RAR5_NC + RAR5_DC + RAR5_LDC..])?,
    })
}

fn slot_to_length(br: &mut RarBits<'_>, slot: usize) -> Result<usize, ArchiveError> {
    if slot < 8 {
        Ok(2 + slot)
    } else {
        let lbits = ((slot / 4) - 1) as u32;
        let base = 2 + ((4 | (slot & 3)) << lbits);
        Ok(base + br.read_bits(lbits)? as usize)
    }
}

pub(super) fn copy_match(
    out: &mut Vec<u8>,
    dist: usize,
    len: usize,
    uncomp_size: usize,
    comp_len: u64,
    limits: &ArchiveLimits,
) -> Result<(), ArchiveError> {
    if dist == 0 || dist > out.len() || out.len().saturating_add(len) > uncomp_size {
        return Err(rar5_corrupt(
            0,
            "RAR5 match distance or length out of range",
        ));
    }
    limits.check_output(LAYER, comp_len, (out.len() + len) as u64)?;
    for _ in 0..len {
        let b = out[out.len() - dist];
        out.push(b);
    }
    Ok(())
}

fn decode_block_symbols(
    br: &mut RarBits<'_>,
    tables: &RarTables,
    block_bit_end: usize,
    uncomp_size: usize,
    dist_cache: &mut [usize; 4],
    out: &mut Vec<u8>,
    limits: &ArchiveLimits,
) -> Result<(), ArchiveError> {
    let comp_len = br.data.len() as u64;
    while br.bit_pos < block_bit_end && out.len() < uncomp_size {
        let sym = usize::from(tables.nc.decode(br)?);
        if sym < 256 {
            limits.check_output(LAYER, comp_len, out.len() as u64 + 1)?;
            out.push(sym as u8);
        } else if (258..=261).contains(&sym) {
            let cidx = sym - 258;
            let dist = dist_cache[cidx];
            for k in (1..=cidx).rev() {
                dist_cache[k] = dist_cache[k - 1];
            }
            dist_cache[0] = dist;
            let rslot = usize::from(tables.rc.decode(br)?);
            let len = slot_to_length(br, rslot)?;
            copy_match(out, dist, len, uncomp_size, comp_len, limits)?;
        } else if sym >= 262 {
            let len = slot_to_length(br, sym - 262)?;
            let dslot = usize::from(tables.dc.decode(br)?);
            let dist = if dslot < 4 {
                dslot + 1
            } else {
                let dbits = ((dslot / 2) - 1) as u32;
                let base = (2 | (dslot & 1)) << dbits;
                let extra = if dbits >= 4 {
                    ((br.read_bits(dbits - 4)? as usize) << 4) | usize::from(tables.ldc.decode(br)?)
                } else {
                    br.read_bits(dbits)? as usize
                };
                base + extra + 1
            };
            *dist_cache = [dist, dist_cache[0], dist_cache[1], dist_cache[2]];
            copy_match(out, dist, len, uncomp_size, comp_len, limits)?;
        } else {
            return Err(ArchiveError::UnsupportedMethod {
                layer: LAYER,
                method: sym as u32,
            });
        }
    }
    Ok(())
}

/// Decompresses a RAR5 v5.0 LZSS + canonical Huffman payload under `limits`.
pub(crate) fn rar5_decompress_lzss(
    comp: &[u8],
    uncomp_size: usize,
    limits: &ArchiveLimits,
) -> Result<Vec<u8>, ArchiveError> {
    let mut br = RarBits::new(comp);
    let mut out = Vec::with_capacity(uncomp_size.min(65_536));
    let mut dist_cache = [1_usize; 4];
    let mut tables: Option<RarTables> = None;
    let mut last_block = false;
    while !last_block && out.len() < uncomp_size {
        br.align_byte();
        let flags = br.read_bits(8)? as u8;
        let csum_expected = br.read_bits(8)? as u8;
        let byte_count = usize::from((flags >> 3) & 3) + 1;
        if byte_count > 3 {
            return Err(rar5_corrupt(
                br.bit_pos >> 3,
                "RAR5 block size byte_count > 3",
            ));
        }
        let mut bsize = 0_usize;
        let mut csum_calc = 0x5a_u8 ^ flags;
        for i in 0..byte_count {
            let b = br.read_bits(8)? as u8;
            csum_calc ^= b;
            bsize |= usize::from(b) << (i * 8);
        }
        if csum_calc != csum_expected {
            return Err(ArchiveError::CorruptChecksum {
                layer: LAYER,
                expected: u64::from(csum_expected),
                actual: u64::from(csum_calc),
            });
        }
        let pad_bits = 7 - usize::from(flags & 7);
        let block_bit_end = br
            .bit_pos
            .saturating_add(bsize.saturating_mul(8))
            .checked_sub(pad_bits)
            .ok_or(ArchiveError::CorruptData {
                layer: LAYER,
                at: (br.bit_pos >> 3) as u64,
                why: "RAR5 empty block underflow",
            })?;
        last_block = (flags & 0x40) != 0;
        if (flags & 0x80) != 0 {
            tables = Some(read_rar5_tables(&mut br)?);
        }
        let Some(ref tbl) = tables else {
            return Err(rar5_corrupt(
                br.bit_pos >> 3,
                "RAR5 block missing Huffman tables",
            ));
        };
        decode_block_symbols(
            &mut br,
            tbl,
            block_bit_end,
            uncomp_size,
            &mut dist_cache,
            &mut out,
            limits,
        )?;
    }
    Ok(out)
}

// --- Canonical RAR5 LZSS/Huffman Encoder ---

pub(super) struct RarBitWriter {
    out: Vec<u8>,
    cur: u8,
    bits: u32,
}

impl RarBitWriter {
    pub(super) const fn new() -> Self {
        Self {
            out: Vec::new(),
            cur: 0,
            bits: 0,
        }
    }

    pub(super) fn write_bits(&mut self, val: u32, n: u32) {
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

    pub(super) fn finish(mut self) -> (Vec<u8>, u8) {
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
        let (body, last_bits) = bw.finish();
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
        out.extend_from_slice(&body);
        off = end;
        first = false;
    }
    out
}
