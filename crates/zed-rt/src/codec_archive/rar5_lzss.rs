//! Pure safe-Rust RAR5 v5.0 LZSS + canonical Huffman block decoder and encoder.

#![forbid(unsafe_code)]

mod enc;

use super::limits::{ArchiveError, ArchiveLimits};

#[cfg(test)]
pub(super) use enc::RarBitWriter;
pub(crate) use enc::rar5_compress_lzss;

const LAYER: &str = "rar";
const RAR5_NC: usize = 306;
const RAR5_DC: usize = 64;
const RAR5_LDC: usize = 16;
const RAR5_RC: usize = 44;
const RAR5_BC: usize = 20;

/// RAR5 v5.0 distance-dependent length bonus applied to explicit length/distance matches.
pub(super) const fn rar5_len_bonus(len: usize, dist: usize) -> usize {
    len + (dist > 0x100) as usize + (dist > 0x2000) as usize + (dist > 0x40000) as usize
}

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

#[expect(
    clippy::too_many_arguments,
    reason = "RAR5 block decoder tracks bitstream, tables, end, size, LRU cache, last len, out, limits"
)]
fn decode_block_symbols(
    br: &mut RarBits<'_>,
    tables: &RarTables,
    block_bit_end: usize,
    uncomp_size: usize,
    dist_cache: &mut [usize; 4],
    last_len: &mut usize,
    out: &mut Vec<u8>,
    limits: &ArchiveLimits,
) -> Result<(), ArchiveError> {
    let comp_len = br.data.len() as u64;
    while br.bit_pos < block_bit_end && out.len() < uncomp_size {
        let sym = usize::from(tables.nc.decode(br)?);
        if sym < 256 {
            limits.check_output(LAYER, comp_len, out.len() as u64 + 1)?;
            out.push(sym as u8);
        } else if sym == 257 {
            if *last_len != 0 {
                copy_match(out, dist_cache[0], *last_len, uncomp_size, comp_len, limits)?;
            }
        } else if (258..=261).contains(&sym) {
            let cidx = sym - 258;
            let dist = dist_cache[cidx];
            for k in (1..=cidx).rev() {
                dist_cache[k] = dist_cache[k - 1];
            }
            dist_cache[0] = dist;
            let rslot = usize::from(tables.rc.decode(br)?);
            let len = slot_to_length(br, rslot)?;
            *last_len = len;
            copy_match(out, dist, len, uncomp_size, comp_len, limits)?;
        } else if sym >= 262 {
            let base_len = slot_to_length(br, sym - 262)?;
            let dslot = usize::from(tables.dc.decode(br)?);
            let dist = if dslot < 4 {
                dslot + 1
            } else {
                let dbits = ((dslot / 2) - 1) as u32;
                let base = ((2 | (dslot & 1)) as u64) << dbits;
                let extra = if dbits >= 4 {
                    (u64::from(br.read_bits(dbits - 4)?) << 4) | u64::from(tables.ldc.decode(br)?)
                } else {
                    u64::from(br.read_bits(dbits)?)
                };
                let d64 = base.saturating_add(extra).saturating_add(1);
                if d64 > out.len() as u64 {
                    return Err(rar5_corrupt(
                        br.bit_pos / 8,
                        "RAR5 match distance out of range",
                    ));
                }
                d64 as usize
            };
            let len = rar5_len_bonus(base_len, dist);
            *last_len = len;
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
    let init_cap = uncomp_size
        .min(comp.len().saturating_mul(8).max(4096))
        .min(limits.max_uncompressed_bytes as usize);
    let mut out = Vec::with_capacity(init_cap);
    let mut dist_cache = [1_usize; 4];
    let mut last_len = 0_usize;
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
        let block_bits =
            bsize
                .saturating_mul(8)
                .checked_sub(pad_bits)
                .ok_or(ArchiveError::CorruptData {
                    layer: LAYER,
                    at: (br.bit_pos >> 3) as u64,
                    why: "RAR5 empty block underflow",
                })?;
        let block_bit_end = br.bit_pos.saturating_add(block_bits);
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
            &mut last_len,
            &mut out,
            limits,
        )?;
    }
    Ok(out)
}
