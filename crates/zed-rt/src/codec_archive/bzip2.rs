//! Pure safe-Rust `bzip2` (`BZh1`..`BZh9`) decoder with multi-stream support,
//! multi-table canonical Huffman, selector MTF, RUNA/RUNB, `O(N)` inverse BWT,
//! RLE1 expansion, legacy randomized-bit support, and exact MSB-first CRC-32.

#![forbid(unsafe_code)]

use super::crc::crc32_bzip2;
use super::limits::{ArchiveError, ArchiveLimits};

const LAYER: &str = "bzip2";
const BLOCK_MAGIC: u64 = 0x3141_5926_5359;
const STREAM_END_MAGIC: u64 = 0x1772_4538_5090;
const MAX_CODE_LEN: usize = 20;

const BZ2_RNUMS: [u16; 512] = [
    619, 720, 127, 481, 931, 816, 813, 233, 566, 247, 985, 724, 205, 454, 863, 491, 741, 242, 949,
    214, 733, 859, 335, 708, 621, 574, 73, 654, 730, 472, 419, 436, 278, 496, 867, 210, 399, 680,
    480, 51, 878, 465, 811, 169, 869, 675, 611, 697, 867, 561, 862, 687, 507, 283, 482, 129, 807,
    591, 733, 623, 150, 238, 59, 379, 684, 877, 625, 169, 643, 105, 170, 607, 520, 932, 727, 476,
    693, 425, 174, 647, 73, 122, 335, 530, 442, 853, 695, 249, 445, 515, 909, 545, 703, 919, 874,
    474, 882, 500, 594, 612, 641, 801, 220, 162, 819, 984, 589, 513, 495, 799, 161, 604, 958, 533,
    221, 400, 386, 867, 600, 782, 382, 596, 414, 171, 516, 375, 682, 485, 911, 276, 98, 553, 163,
    354, 666, 933, 424, 341, 533, 870, 227, 730, 475, 186, 263, 647, 537, 686, 600, 224, 469, 68,
    770, 919, 190, 373, 294, 822, 808, 206, 184, 943, 795, 384, 383, 461, 404, 758, 839, 887, 715,
    67, 618, 276, 204, 918, 873, 777, 604, 560, 951, 160, 578, 722, 79, 804, 96, 409, 713, 940,
    652, 934, 970, 447, 318, 353, 859, 672, 112, 785, 645, 863, 803, 350, 139, 93, 354, 99, 820,
    908, 609, 772, 154, 274, 580, 184, 79, 626, 630, 742, 653, 282, 762, 623, 680, 81, 927, 626,
    789, 125, 411, 521, 938, 300, 821, 78, 343, 175, 128, 250, 170, 774, 972, 275, 999, 639, 495,
    78, 352, 126, 857, 956, 358, 619, 580, 124, 737, 594, 701, 612, 669, 112, 134, 694, 363, 992,
    809, 743, 168, 974, 944, 375, 748, 52, 600, 747, 642, 182, 862, 81, 344, 805, 988, 739, 511,
    655, 814, 334, 249, 515, 897, 955, 664, 981, 649, 113, 974, 459, 893, 228, 433, 837, 553, 268,
    926, 240, 102, 654, 459, 51, 686, 754, 806, 760, 493, 403, 415, 394, 687, 700, 946, 670, 656,
    610, 738, 392, 760, 799, 887, 653, 978, 321, 576, 617, 626, 502, 894, 679, 243, 440, 680, 879,
    194, 572, 640, 724, 926, 56, 204, 700, 707, 151, 457, 449, 797, 195, 791, 558, 945, 679, 297,
    59, 87, 824, 713, 663, 412, 693, 342, 606, 134, 108, 571, 364, 631, 212, 174, 643, 304, 329,
    343, 97, 430, 751, 497, 314, 983, 374, 822, 928, 140, 206, 73, 263, 980, 736, 876, 478, 430,
    305, 170, 514, 364, 692, 829, 82, 855, 953, 676, 246, 369, 970, 294, 750, 807, 827, 150, 790,
    288, 923, 804, 378, 215, 828, 592, 281, 565, 555, 710, 82, 896, 831, 547, 261, 524, 462, 293,
    465, 502, 56, 661, 821, 976, 991, 658, 869, 905, 758, 745, 193, 768, 550, 608, 933, 378, 286,
    215, 979, 792, 961, 61, 688, 793, 644, 986, 403, 106, 366, 905, 644, 372, 567, 466, 434, 645,
    210, 389, 550, 919, 135, 780, 773, 635, 389, 707, 100, 626, 958, 165, 504, 920, 176, 193, 713,
    857, 265, 203, 50, 668, 108, 645, 990, 626, 197, 510, 357, 358, 850, 858, 364, 936, 638,
];

pub(super) struct MsbReader<'a> {
    data: &'a [u8],
    pos: usize,
    buf: u64,
    bits: u32,
}

impl<'a> MsbReader<'a> {
    pub(super) const fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            pos: 0,
            buf: 0,
            bits: 0,
        }
    }

    pub(super) fn read_bits(&mut self, n: u32) -> Result<u64, ArchiveError> {
        while self.bits < n && self.pos < self.data.len() {
            self.buf = (self.buf << 8) | u64::from(self.data[self.pos]);
            self.pos += 1;
            self.bits += 8;
        }
        if self.bits < n {
            return Err(ArchiveError::truncated(LAYER, self.pos as u64));
        }
        self.bits -= n;
        Ok((self.buf >> self.bits) & ((1_u64 << n) - 1))
    }

    fn align_byte(&mut self) {
        let drop_bits = self.bits & 7;
        self.bits -= drop_bits;
    }

    const fn bytes_consumed(&self) -> usize {
        self.pos - (self.bits / 8) as usize
    }
}

pub(super) struct BzHuff {
    min_len: usize,
    max_len: usize,
    limit: [i32; MAX_CODE_LEN + 2],
    base: [i32; MAX_CODE_LEN + 2],
    perm: Vec<u16>,
}

impl BzHuff {
    pub(super) fn from_lengths(lengths: &[u8]) -> Self {
        let mut min_len = MAX_CODE_LEN;
        let mut max_len = 0_usize;
        for &l in lengths {
            let lu = usize::from(l);
            min_len = min_len.min(lu);
            max_len = max_len.max(lu);
        }
        let mut perm = Vec::with_capacity(lengths.len());
        let mut base = [0_i32; MAX_CODE_LEN + 2];
        let mut limit = [-1_i32; MAX_CODE_LEN + 2];
        for len in min_len..=max_len {
            for (sym, &l) in lengths.iter().enumerate() {
                if usize::from(l) == len {
                    perm.push(sym as u16);
                }
            }
        }
        let mut counts = [0_i32; MAX_CODE_LEN + 2];
        for &l in lengths {
            counts[usize::from(l)] += 1;
        }
        let mut vec_code = 0_i32;
        let mut b_acc = 0_i32;
        for len in min_len..=max_len {
            base[len] = b_acc - vec_code;
            b_acc += counts[len];
            vec_code += counts[len];
            limit[len] = vec_code - 1;
            vec_code <<= 1;
        }
        Self {
            min_len,
            max_len,
            limit,
            base,
            perm,
        }
    }

    pub(super) fn decode(&self, br: &mut MsbReader<'_>) -> Result<u16, ArchiveError> {
        let mut zn = self.min_len;
        let mut zvec = br.read_bits(zn as u32)? as i32;
        while zvec > self.limit[zn] {
            zn += 1;
            if zn > self.max_len {
                return Err(ArchiveError::corrupt(
                    LAYER,
                    br.pos as u64,
                    "bzip2 huffman code exceeded max length",
                ));
            }
            zvec = (zvec << 1) | (br.read_bits(1)? as i32);
        }
        let idx = (zvec + self.base[zn]) as usize;
        self.perm
            .get(idx)
            .copied()
            .ok_or(ArchiveError::CorruptData {
                layer: LAYER,
                at: br.pos as u64,
                why: "bzip2 huffman index out of range",
            })
    }
}

pub(super) fn read_symbol_map(br: &mut MsbReader<'_>) -> Result<Vec<u8>, ArchiveError> {
    let l1 = br.read_bits(16)? as u16;
    let mut syms = Vec::new();
    for g in 0..16_usize {
        if (l1 & (1 << (15 - g))) != 0 {
            let l2 = br.read_bits(16)? as u16;
            for b in 0..16_usize {
                if (l2 & (1 << (15 - b))) != 0 {
                    syms.push((g * 16 + b) as u8);
                }
            }
        }
    }
    if syms.is_empty() {
        return Err(ArchiveError::corrupt(
            LAYER,
            br.pos as u64,
            "empty bzip2 symbol map",
        ));
    }
    Ok(syms)
}

pub(super) fn read_selectors(
    br: &mut MsbReader<'_>,
    n_groups: usize,
) -> Result<Vec<usize>, ArchiveError> {
    let n_sel = br.read_bits(15)? as usize;
    if n_sel == 0 {
        return Err(ArchiveError::corrupt(
            LAYER,
            br.pos as u64,
            "zero bzip2 selectors",
        ));
    }
    let mut mtf: Vec<usize> = (0..n_groups).collect();
    let mut selectors = Vec::with_capacity(n_sel);
    for _ in 0..n_sel {
        let mut idx = 0_usize;
        while br.read_bits(1)? == 1 {
            idx += 1;
            if idx >= n_groups {
                return Err(ArchiveError::corrupt(
                    LAYER,
                    br.pos as u64,
                    "selector MTF index out of range",
                ));
            }
        }
        let grp = mtf.remove(idx);
        mtf.insert(0, grp);
        selectors.push(grp);
    }
    Ok(selectors)
}

pub(super) fn read_huffman_tables(
    br: &mut MsbReader<'_>,
    n_groups: usize,
    alpha_size: usize,
) -> Result<Vec<BzHuff>, ArchiveError> {
    let mut tables = Vec::with_capacity(n_groups);
    for _ in 0..n_groups {
        let mut cur = br.read_bits(5)? as i32;
        let mut lens = vec![0_u8; alpha_size];
        for slot in &mut lens {
            loop {
                if !(1..=MAX_CODE_LEN as i32).contains(&cur) {
                    return Err(ArchiveError::corrupt(
                        LAYER,
                        br.pos as u64,
                        "delta code length out of range",
                    ));
                }
                if br.read_bits(1)? == 0 {
                    break;
                }
                if br.read_bits(1)? == 0 {
                    cur += 1;
                } else {
                    cur -= 1;
                }
            }
            *slot = cur as u8;
        }
        tables.push(BzHuff::from_lengths(&lens));
    }
    Ok(tables)
}

pub(super) fn decode_mtf_bwt(
    br: &mut MsbReader<'_>,
    sym_map: &[u8],
    selectors: &[usize],
    tables: &[BzHuff],
    max_block: usize,
) -> Result<Vec<u8>, ArchiveError> {
    let eob = (sym_map.len() + 1) as u16;
    let mut mtf: Vec<u8> = sym_map.to_vec();
    let mut bwt = Vec::new();
    let mut group_idx = 0_usize;
    let mut group_pos = 0_usize;
    let mut cur_table = selectors[0];
    let mut run_shift = 0_u32;
    let mut run_acc = 0_usize;
    loop {
        if group_pos == 50 {
            group_pos = 0;
            group_idx += 1;
            cur_table = *selectors.get(group_idx).ok_or(ArchiveError::CorruptData {
                layer: LAYER,
                at: br.pos as u64,
                why: "ran out of bzip2 selectors",
            })?;
        }
        group_pos += 1;
        let sym = tables[cur_table].decode(br)?;
        if sym == 0 || sym == 1 {
            let bit = usize::from(sym) + 1;
            let inc = bit
                .checked_shl(run_shift)
                .ok_or(ArchiveError::CorruptData {
                    layer: LAYER,
                    at: br.pos as u64,
                    why: "RUNA/RUNB shift overflow",
                })?;
            run_acc = run_acc.saturating_add(inc);
            run_shift += 1;
            continue;
        }
        if run_acc > 0 {
            if bwt.len().saturating_add(run_acc) > max_block {
                return Err(ArchiveError::corrupt(
                    LAYER,
                    br.pos as u64,
                    "bzip2 block exceeded declared block size",
                ));
            }
            bwt.resize(bwt.len() + run_acc, mtf[0]);
            run_acc = 0;
            run_shift = 0;
        }
        if sym == eob {
            return Ok(bwt);
        }
        let mtf_idx = usize::from(sym - 1);
        let byte = mtf.remove(mtf_idx);
        mtf.insert(0, byte);
        if bwt.len() >= max_block {
            return Err(ArchiveError::corrupt(
                LAYER,
                br.pos as u64,
                "bzip2 block exceeded declared block size",
            ));
        }
        bwt.push(byte);
    }
}

pub(super) fn inverse_bwt_and_rle1(
    bwt: &[u8],
    orig_ptr: usize,
    randomized: bool,
    total_in: u64,
    out: &mut Vec<u8>,
    limits: &ArchiveLimits,
) -> Result<u32, ArchiveError> {
    let n = bwt.len();
    if n == 0 {
        return Ok(crc32_bzip2(&[]));
    }
    if orig_ptr >= n {
        return Err(ArchiveError::corrupt(LAYER, 0, "orig_ptr >= block length"));
    }
    let (mut counts, mut cftab, mut sum) = ([0_usize; 256], [0_usize; 256], 0_usize);
    for &b in bwt {
        counts[usize::from(b)] += 1;
    }
    for i in 0..256 {
        cftab[i] = sum;
        sum += counts[i];
    }
    let mut tt = vec![0_u32; n];
    for (i, &b) in bwt.iter().enumerate() {
        let slot = &mut cftab[usize::from(b)];
        tt[*slot] = i as u32;
        *slot += 1;
    }
    let rem_cap = limits
        .max_uncompressed_bytes
        .saturating_sub(out.len() as u64);
    let mut block_out = Vec::with_capacity(n.min(rem_cap.min(65_536) as usize));
    let (mut idx, mut r_idx, mut r_cnt) = (tt[orig_ptr] as usize, 0_usize, 0_usize);
    let (mut prev_b, mut run_len, mut expect_rep) = (0_u8, 0_u8, false);
    for _ in 0..n {
        let mut ch = bwt[idx];
        idx = tt[idx] as usize;
        if randomized {
            if r_cnt == 0 {
                r_cnt = usize::from(BZ2_RNUMS[r_idx]);
                r_idx = (r_idx + 1) & 511;
            }
            r_cnt = r_cnt.saturating_sub(1);
            if r_cnt == 1 {
                ch ^= 1;
            }
        }
        if expect_rep {
            let rep = usize::from(ch);
            limits.check_output(LAYER, total_in, (out.len() + block_out.len() + rep) as u64)?;
            block_out.resize(block_out.len() + rep, prev_b);
            run_len = 0;
            expect_rep = false;
            continue;
        }
        limits.check_output(LAYER, total_in, (out.len() + block_out.len() + 1) as u64)?;
        block_out.push(ch);
        if run_len > 0 && ch == prev_b {
            run_len += 1;
            if run_len == 4 {
                expect_rep = true;
            }
        } else {
            prev_b = ch;
            run_len = 1;
        }
    }
    if expect_rep {
        return Err(ArchiveError::corrupt(
            LAYER,
            0,
            "truncated bzip2 RLE1 run at block end",
        ));
    }
    let crc = crc32_bzip2(&block_out);
    out.extend_from_slice(&block_out);
    Ok(crc)
}

fn decode_one_stream(
    data: &[u8],
    total_in: u64,
    out: &mut Vec<u8>,
    limits: &ArchiveLimits,
) -> Result<usize, ArchiveError> {
    if data.len() < 14 {
        return Err(ArchiveError::Truncated {
            layer: LAYER,
            at: 0,
        });
    }
    if &data[0..3] != b"BZh" || !(b'1'..=b'9').contains(&data[3]) {
        return Err(ArchiveError::CorruptData {
            layer: LAYER,
            at: 0,
            why: "invalid bzip2 header magic",
        });
    }
    let max_block = usize::from(data[3] - b'0') * 100_000;
    let mut br = MsbReader::new(&data[4..]);
    let mut combined_crc = 0_u32;
    loop {
        let magic = br.read_bits(48)?;
        if magic == STREAM_END_MAGIC {
            let expected_combined = br.read_bits(32)? as u32;
            if combined_crc != expected_combined {
                return Err(ArchiveError::bad_crc(
                    LAYER,
                    u64::from(expected_combined),
                    u64::from(combined_crc),
                ));
            }
            br.align_byte();
            return Ok(4 + br.bytes_consumed());
        }
        if magic != BLOCK_MAGIC {
            return Err(ArchiveError::CorruptData {
                layer: LAYER,
                at: (4 + br.pos) as u64,
                why: "unexpected bzip2 block magic",
            });
        }
        let expected_crc = br.read_bits(32)? as u32;
        let randomized = br.read_bits(1)? == 1;
        let orig_ptr = br.read_bits(24)? as usize;
        let sym_map = read_symbol_map(&mut br)?;
        let n_groups = br.read_bits(3)? as usize;
        if !(2..=6).contains(&n_groups) {
            return Err(ArchiveError::CorruptData {
                layer: LAYER,
                at: (4 + br.pos) as u64,
                why: "bzip2 n_groups outside 2..=6",
            });
        }
        let selectors = read_selectors(&mut br, n_groups)?;
        let tables = read_huffman_tables(&mut br, n_groups, sym_map.len() + 2)?;
        let bwt = decode_mtf_bwt(&mut br, &sym_map, &selectors, &tables, max_block)?;
        let actual_crc = inverse_bwt_and_rle1(&bwt, orig_ptr, randomized, total_in, out, limits)?;
        if actual_crc != expected_crc {
            return Err(ArchiveError::bad_crc(
                LAYER,
                u64::from(expected_crc),
                u64::from(actual_crc),
            ));
        }
        combined_crc = combined_crc.rotate_left(1) ^ actual_crc;
    }
}

/// Decodes a single or concatenated multi-stream `bzip2` (`BZh1`..`BZh9`) payload.
pub fn bzip2_decode(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<u8>, ArchiveError> {
    if data.is_empty() {
        return Err(ArchiveError::Truncated {
            layer: LAYER,
            at: 0,
        });
    }
    let mut out = Vec::new();
    let mut pos = 0_usize;
    let total_in = data.len() as u64;
    while pos < data.len() {
        let used = decode_one_stream(&data[pos..], total_in, &mut out, limits)?;
        pos += used;
    }
    Ok(out)
}
