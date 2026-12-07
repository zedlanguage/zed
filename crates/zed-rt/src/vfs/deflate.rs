//! Pure safe Rust RFC 1951 raw DEFLATE streaming decompressor (`inflate_deflate_streaming`)
//! and IEEE 802.3 CRC-32 verifier (`Crc32Hasher` / `crc32_ieee`) with incremental
//! [`NestedInflationAllowance`] anti-zip-bomb enforcement in bounded `O(1)` memory.

#![forbid(unsafe_code)]

use super::budget::NestedInflationAllowance;
use super::error::VfsError;
use super::slice::VfsSlice;

const WINDOW_SIZE: usize = 32 * 1024;
const WINDOW_MASK: usize = WINDOW_SIZE - 1;
const IN_BUF_SIZE: usize = 16 * 1024;
const OUT_FLUSH_SIZE: usize = 4096;
const MAX_BITS: usize = 15;

const CL_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

const LEN_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LEN_EXTRA: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];

const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DIST_EXTRA: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

const CRC32_NIBBLE: [u32; 16] = [
    0x0000_0000,
    0x1DB7_1064,
    0x3B6E_20C8,
    0x26D9_30AC,
    0x76DC_4190,
    0x6B6B_51F4,
    0x4DB2_6158,
    0x5005_713C,
    0xEDB8_8320,
    0xF00F_9344,
    0xD6D6_A3E8,
    0xCB61_B38C,
    0x9B64_C2B0,
    0x86D3_D2D4,
    0xA00A_E278,
    0xBDBD_F21C,
];

/// Streaming IEEE 802.3 CRC-32 calculator (ZIP standard polynomial `0xEDB88320`).
#[derive(Clone, Copy, Debug)]
pub struct Crc32Hasher {
    state: u32,
}

impl Default for Crc32Hasher {
    fn default() -> Self {
        Self::new()
    }
}

impl Crc32Hasher {
    /// Initializes a fresh CRC-32 state.
    #[must_use]
    pub const fn new() -> Self {
        Self { state: 0xFFFF_FFFF }
    }

    /// Feeds `bytes` into the running CRC-32 digest.
    pub fn update(&mut self, bytes: &[u8]) {
        let mut c = self.state;
        for &b in bytes {
            c ^= u32::from(b);
            c = (c >> 4) ^ CRC32_NIBBLE[(c & 0x0F) as usize];
            c = (c >> 4) ^ CRC32_NIBBLE[(c & 0x0F) as usize];
        }
        self.state = c;
    }

    /// Finalizes and returns the IEEE 802.3 CRC-32 checksum.
    #[must_use]
    pub const fn finalize(self) -> u32 {
        !self.state
    }
}

/// Computes the IEEE 802.3 CRC-32 checksum of `bytes`.
#[must_use]
pub fn crc32_ieee(bytes: &[u8]) -> u32 {
    let mut h = Crc32Hasher::new();
    h.update(bytes);
    h.finalize()
}

fn deflate_err(detail: impl Into<String>) -> VfsError {
    VfsError::DecompressFailed {
        codec: "deflate".to_owned(),
        detail: detail.into(),
    }
}

struct BitReader<'a> {
    slice: &'a VfsSlice,
    slice_pos: u64,
    buf: Vec<u8>,
    buf_pos: usize,
    buf_len: usize,
    bit_buf: u64,
    bit_count: u32,
}

impl<'a> BitReader<'a> {
    fn new(slice: &'a VfsSlice) -> Self {
        Self {
            slice,
            slice_pos: 0,
            buf: vec![0u8; IN_BUF_SIZE],
            buf_pos: 0,
            buf_len: 0,
            bit_buf: 0,
            bit_count: 0,
        }
    }

    fn next_byte(&mut self) -> Result<u8, VfsError> {
        if self.buf_pos >= self.buf_len {
            let n = self.slice.read_at(self.slice_pos, &mut self.buf)?;
            if n == 0 {
                return Err(deflate_err("unexpected end of DEFLATE stream"));
            }
            self.slice_pos = self.slice_pos.saturating_add(n as u64);
            self.buf_pos = 0;
            self.buf_len = n;
        }
        let b = self.buf[self.buf_pos];
        self.buf_pos += 1;
        Ok(b)
    }

    fn read_bits(&mut self, n: u32) -> Result<u32, VfsError> {
        while self.bit_count < n {
            let byte = self.next_byte()?;
            self.bit_buf |= u64::from(byte) << self.bit_count;
            self.bit_count += 8;
        }
        let mask = if n == 0 { 0 } else { (1u64 << n) - 1 };
        let val = (self.bit_buf & mask) as u32;
        self.bit_buf >>= n;
        self.bit_count -= n;
        Ok(val)
    }

    fn align_to_byte(&mut self) {
        let drop_bits = self.bit_count & 7;
        self.bit_buf >>= drop_bits;
        self.bit_count -= drop_bits;
    }

    fn read_aligned_u16(&mut self) -> Result<u16, VfsError> {
        let lo = self.read_bits(8)? as u16;
        let hi = self.read_bits(8)? as u16;
        Ok(lo | (hi << 8))
    }
}

struct HuffTable {
    counts: [u16; MAX_BITS + 1],
    symbols: Vec<u16>,
    max_len: usize,
}

impl HuffTable {
    fn from_lengths(lengths: &[u8]) -> Result<Self, VfsError> {
        let mut counts = [0u16; MAX_BITS + 1];
        let mut max_len = 0usize;
        for &len in lengths {
            let l = usize::from(len);
            if l > 0 {
                counts[l] = counts[l].saturating_add(1);
                if l > max_len {
                    max_len = l;
                }
            }
        }
        if max_len == 0 {
            return Ok(Self {
                counts,
                symbols: Vec::new(),
                max_len: 0,
            });
        }
        let mut left = 1i32;
        for &c in counts.iter().skip(1) {
            left = (left << 1) - i32::from(c);
            if left < 0 {
                return Err(deflate_err("oversubscribed Huffman tree"));
            }
        }
        let mut offsets = [0usize; MAX_BITS + 1];
        let mut total = 0usize;
        for bits in 1..=MAX_BITS {
            offsets[bits] = total;
            total += usize::from(counts[bits]);
        }
        let mut symbols = vec![0u16; total];
        for (sym, &len) in lengths.iter().enumerate() {
            let l = usize::from(len);
            if l > 0 {
                symbols[offsets[l]] = sym as u16;
                offsets[l] += 1;
            }
        }
        Ok(Self {
            counts,
            symbols,
            max_len,
        })
    }

    fn decode(&self, br: &mut BitReader<'_>) -> Result<u16, VfsError> {
        let mut code = 0i32;
        let mut first = 0i32;
        let mut index = 0usize;
        for bits in 1..=self.max_len {
            code |= br.read_bits(1)? as i32;
            let count = i32::from(self.counts[bits]);
            if code - count < first {
                let sym_idx = index + (code - first) as usize;
                if let Some(&sym) = self.symbols.get(sym_idx) {
                    return Ok(sym);
                }
                break;
            }
            index += count as usize;
            first = (first + count) << 1;
            code <<= 1;
        }
        Err(deflate_err("invalid Huffman code"))
    }
}

struct WindowSink<'a> {
    window: Vec<u8>,
    win_pos: usize,
    out_buf: Vec<u8>,
    total_emitted: u64,
    compressed_len: u64,
    allowance: &'a NestedInflationAllowance,
    sink: &'a mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
}

impl<'a> WindowSink<'a> {
    fn new(
        compressed_len: u64,
        allowance: &'a NestedInflationAllowance,
        sink: &'a mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
    ) -> Self {
        Self {
            window: vec![0u8; WINDOW_SIZE],
            win_pos: 0,
            out_buf: Vec::with_capacity(OUT_FLUSH_SIZE),
            total_emitted: 0,
            compressed_len,
            allowance,
            sink,
        }
    }

    fn push_byte(&mut self, b: u8) -> Result<(), VfsError> {
        self.window[self.win_pos] = b;
        self.win_pos = (self.win_pos + 1) & WINDOW_MASK;
        self.out_buf.push(b);
        if self.out_buf.len() >= OUT_FLUSH_SIZE {
            self.flush()?;
        }
        Ok(())
    }

    fn copy_backref(&mut self, dist: usize, length: usize) -> Result<(), VfsError> {
        let produced = self.total_emitted.saturating_add(self.out_buf.len() as u64);
        if dist == 0 || dist > WINDOW_SIZE || (dist as u64) > produced {
            return Err(deflate_err("DEFLATE back-reference distance out of range"));
        }
        for _ in 0..length {
            let src_idx = self.win_pos.wrapping_sub(dist) & WINDOW_MASK;
            let b = self.window[src_idx];
            self.push_byte(b)?;
        }
        Ok(())
    }

    fn flush(&mut self) -> Result<(), VfsError> {
        if self.out_buf.is_empty() {
            return Ok(());
        }
        let delta = self.out_buf.len() as u64;
        self.allowance
            .reserve_inflated_bytes(delta, self.total_emitted, self.compressed_len)?;
        (self.sink)(&self.out_buf)?;
        self.total_emitted = self.total_emitted.saturating_add(delta);
        self.out_buf.clear();
        Ok(())
    }
}

fn fixed_tables() -> Result<(HuffTable, HuffTable), VfsError> {
    let mut lit = [0u8; 288];
    for (i, slot) in lit.iter_mut().enumerate() {
        *slot = match i {
            0..=143 => 8,
            144..=255 => 9,
            256..=279 => 7,
            _ => 8,
        };
    }
    let dist = [5u8; 32];
    Ok((
        HuffTable::from_lengths(&lit)?,
        HuffTable::from_lengths(&dist)?,
    ))
}

fn read_dynamic_tables(br: &mut BitReader<'_>) -> Result<(HuffTable, HuffTable), VfsError> {
    let hlit = (br.read_bits(5)? as usize) + 257;
    let hdist = (br.read_bits(5)? as usize) + 1;
    let hclen = (br.read_bits(4)? as usize) + 4;
    if hlit > 286 || hdist > 30 {
        return Err(deflate_err("dynamic Huffman header counts out of range"));
    }
    let mut cl_lens = [0u8; 19];
    for &idx in CL_ORDER.iter().take(hclen) {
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
                let Some(&prev) = lengths.last() else {
                    return Err(deflate_err("repeat code 16 with no previous length"));
                };
                let rep = (br.read_bits(2)? as usize) + 3;
                if lengths.len() + rep > total {
                    return Err(deflate_err("Huffman length repeat overflows table"));
                }
                lengths.resize(lengths.len() + rep, prev);
            }
            17 => {
                let rep = (br.read_bits(3)? as usize) + 3;
                if lengths.len() + rep > total {
                    return Err(deflate_err("Huffman zero repeat 17 overflows table"));
                }
                lengths.resize(lengths.len() + rep, 0);
            }
            _ => {
                let rep = (br.read_bits(7)? as usize) + 11;
                if lengths.len() + rep > total {
                    return Err(deflate_err("Huffman zero repeat 18 overflows table"));
                }
                lengths.resize(lengths.len() + rep, 0);
            }
        }
    }
    if lengths[256] == 0 {
        return Err(deflate_err("dynamic Huffman table missing EOB symbol 256"));
    }
    let lit_table = HuffTable::from_lengths(&lengths[..hlit])?;
    let dist_table = HuffTable::from_lengths(&lengths[hlit..])?;
    Ok((lit_table, dist_table))
}

fn decode_huffman_block(
    br: &mut BitReader<'_>,
    lit_table: &HuffTable,
    dist_table: &HuffTable,
    ws: &mut WindowSink<'_>,
) -> Result<(), VfsError> {
    loop {
        let sym = lit_table.decode(br)?;
        if sym < 256 {
            ws.push_byte(sym as u8)?;
        } else if sym == 256 {
            return Ok(());
        } else {
            let lidx = usize::from(sym).saturating_sub(257);
            if lidx >= LEN_BASE.len() {
                return Err(deflate_err("invalid DEFLATE length symbol"));
            }
            let length =
                usize::from(LEN_BASE[lidx]) + br.read_bits(u32::from(LEN_EXTRA[lidx]))? as usize;
            let dsym = usize::from(dist_table.decode(br)?);
            if dsym >= DIST_BASE.len() {
                return Err(deflate_err("invalid DEFLATE distance symbol"));
            }
            let dist =
                usize::from(DIST_BASE[dsym]) + br.read_bits(u32::from(DIST_EXTRA[dsym]))? as usize;
            ws.copy_backref(dist, length)?;
        }
    }
}

/// Streams a raw RFC 1951 DEFLATE payload from `compressed` directly into `sink`
/// using bounded `O(1)` memory (`32 KiB` window + `16 KiB` read buffer) while
/// enforcing `allowance` incrementally on every emitted chunk.
///
/// Returns total uncompressed byte count emitted.
pub fn inflate_deflate_streaming(
    compressed: &VfsSlice,
    allowance: &NestedInflationAllowance,
    sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
) -> Result<u64, VfsError> {
    let mut br = BitReader::new(compressed);
    let mut ws = WindowSink::new(compressed.len(), allowance, sink);
    loop {
        let bfinal = br.read_bits(1)?;
        let btype = br.read_bits(2)?;
        match btype {
            0 => {
                br.align_to_byte();
                let len = br.read_aligned_u16()?;
                let nlen = br.read_aligned_u16()?;
                if len != !nlen {
                    return Err(deflate_err("stored block LEN/NLEN complement mismatch"));
                }
                for _ in 0..len {
                    let b = br.read_bits(8)? as u8;
                    ws.push_byte(b)?;
                }
            }
            1 => {
                let (lt, dt) = fixed_tables()?;
                decode_huffman_block(&mut br, &lt, &dt, &mut ws)?;
            }
            2 => {
                let (lt, dt) = read_dynamic_tables(&mut br)?;
                decode_huffman_block(&mut br, &lt, &dt, &mut ws)?;
            }
            _ => return Err(deflate_err("reserved DEFLATE block type 3")),
        }
        if bfinal != 0 {
            break;
        }
    }
    ws.flush()?;
    Ok(ws.total_emitted)
}
