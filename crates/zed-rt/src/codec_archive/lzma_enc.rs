//! Deterministic `O(N)` pure safe-Rust LZMA2 encoder (`lc=3, lp=0, pb=2`,
//! props `0x5d`) emitting real LZMA range-coded chunks (with greedy 3-byte hash
//! matching) and uncompressed LZMA2 chunks when data does not shrink.

#![forbid(unsafe_code)]

const INIT_PROB: u16 = 1024;
const PROPS_DEFAULT: u8 = 0x5d; // lc=3, lp=0, pb=2
const CHUNK_LIMIT: usize = 32_768;

struct RangeEncoder {
    out: Vec<u8>,
    low: u64,
    range: u32,
    cache: u8,
    cache_size: u64,
}

impl RangeEncoder {
    fn new(cap: usize) -> Self {
        Self {
            out: Vec::with_capacity(cap),
            low: 0,
            range: u32::MAX,
            cache: 0,
            cache_size: 1,
        }
    }

    fn shift_low(&mut self) {
        let low_hi = (self.low >> 32) as u32;
        if (self.low as u32) < 0xff00_0000 || low_hi != 0 {
            let mut temp = self.cache;
            loop {
                self.out.push(temp.wrapping_add(low_hi as u8));
                temp = 0xff;
                self.cache_size -= 1;
                if self.cache_size == 0 {
                    break;
                }
            }
            self.cache = ((self.low >> 24) & 0xff) as u8;
        }
        self.cache_size += 1;
        self.low = u64::from((self.low as u32) << 8);
    }

    fn normalize(&mut self) {
        if self.range < 0x0100_0000 {
            self.range <<= 8;
            self.shift_low();
        }
    }

    fn encode_bit(&mut self, prob: &mut u16, bit: u32) {
        let bound = (self.range >> 11) * u32::from(*prob);
        if bit == 0 {
            self.range = bound;
            *prob = (*prob).wrapping_add((2048 - *prob) >> 5);
        } else {
            self.low += u64::from(bound);
            self.range -= bound;
            *prob = (*prob).wrapping_sub(*prob >> 5);
        }
        self.normalize();
    }

    fn encode_tree(&mut self, probs: &mut [u16], bits: u32, sym: u32) {
        let mut m = 1_usize;
        for shift in (0..bits).rev() {
            let bit = (sym >> shift) & 1;
            self.encode_bit(&mut probs[m], bit);
            m = (m << 1) | (bit as usize);
        }
    }

    fn encode_reverse_tree(&mut self, probs: &mut [u16], bits: u32, mut sym: u32) {
        let mut m = 1_usize;
        for _ in 0..bits {
            let bit = sym & 1;
            self.encode_bit(&mut probs[m - 1], bit);
            m = (m << 1) | (bit as usize);
            sym >>= 1;
        }
    }

    fn encode_direct(&mut self, val: u32, bits: u32) {
        for shift in (0..bits).rev() {
            self.range >>= 1;
            if ((val >> shift) & 1) != 0 {
                self.low += u64::from(self.range);
            }
            self.normalize();
        }
    }

    fn finish(mut self) -> Vec<u8> {
        for _ in 0..5 {
            self.shift_low();
        }
        self.out
    }
}

struct LenEncoder {
    choice: u16,
    choice2: u16,
    low: [[u16; 8]; 4],
    mid: [[u16; 8]; 4],
    high: [u16; 256],
}

impl LenEncoder {
    const fn new() -> Self {
        Self {
            choice: INIT_PROB,
            choice2: INIT_PROB,
            low: [[INIT_PROB; 8]; 4],
            mid: [[INIT_PROB; 8]; 4],
            high: [INIT_PROB; 256],
        }
    }

    fn encode(&mut self, rc: &mut RangeEncoder, ps: usize, len_minus_2: usize) {
        if len_minus_2 < 8 {
            rc.encode_bit(&mut self.choice, 0);
            rc.encode_tree(&mut self.low[ps], 3, len_minus_2 as u32);
        } else if len_minus_2 < 16 {
            rc.encode_bit(&mut self.choice, 1);
            rc.encode_bit(&mut self.choice2, 0);
            rc.encode_tree(&mut self.mid[ps], 3, (len_minus_2 - 8) as u32);
        } else {
            rc.encode_bit(&mut self.choice, 1);
            rc.encode_bit(&mut self.choice2, 1);
            rc.encode_tree(&mut self.high, 8, (len_minus_2 - 16) as u32);
        }
    }
}

fn dist_pos_slot(dist: usize) -> usize {
    if dist < 4 {
        return dist;
    }
    let msb = (usize::BITS - 1 - dist.leading_zeros()) as usize;
    (msb << 1) + ((dist >> (msb - 1)) & 1)
}

fn hash3(chunk: &[u8], i: usize) -> usize {
    ((usize::from(chunk[i]) << 10) ^ (usize::from(chunk[i + 1]) << 5) ^ usize::from(chunk[i + 2]))
        & 4095
}

fn encode_literal(
    rc: &mut RangeEncoder,
    lit_probs: &mut [u16],
    chunk: &[u8],
    i: usize,
    state: usize,
    rep0: usize,
) -> usize {
    let prev_b = if i > 0 { chunk[i - 1] } else { 0 };
    let lit_idx = usize::from(prev_b) >> 5;
    let probs = &mut lit_probs[lit_idx * 0x300..(lit_idx + 1) * 0x300];
    let byte = chunk[i];
    let mut sym = 1_usize;
    let mut matched = state >= 7;
    let mut match_b = if matched && rep0 < i {
        chunk[i - rep0 - 1]
    } else {
        0
    };
    for shift in (0..8).rev() {
        let bit = usize::from((byte >> shift) & 1);
        if matched {
            let mbit = usize::from((match_b >> 7) & 1);
            match_b <<= 1;
            rc.encode_bit(&mut probs[((1 + mbit) << 8) + sym], bit as u32);
            if mbit != bit {
                matched = false;
            }
        } else {
            rc.encode_bit(&mut probs[sym], bit as u32);
        }
        sym = (sym << 1) | bit;
    }
    if state < 4 {
        0
    } else if state < 10 {
        state - 3
    } else {
        state - 6
    }
}

fn find_greedy_match(
    chunk: &[u8],
    i: usize,
    head: &mut [u32; 4096],
    prev: &mut [u32],
) -> (usize, usize) {
    if i + 3 > chunk.len() {
        return (0, 0);
    }
    let h = hash3(chunk, i);
    let mut cur = head[h];
    prev[i] = cur;
    head[h] = i as u32;
    let max_len = (chunk.len() - i).min(273);
    let mut best_len = 0_usize;
    let mut best_dist = 0_usize;
    let mut steps = 0_u32;
    while cur != u32::MAX && steps < 8 {
        let p = cur as usize;
        let mut mlen = 0;
        while mlen < max_len && chunk[p + mlen] == chunk[i + mlen] {
            mlen += 1;
        }
        if mlen >= 3 && mlen > best_len {
            best_len = mlen;
            best_dist = i - p - 1;
            if best_len == max_len {
                break;
            }
        }
        cur = prev[p];
        steps += 1;
    }
    (best_len, best_dist)
}

fn encode_lzma_chunk(chunk: &[u8]) -> Vec<u8> {
    let mut rc = RangeEncoder::new(chunk.len() / 2 + 16);
    let mut state = 0_usize;
    let mut reps = [0_usize; 4];
    let mut is_match = [[INIT_PROB; 4]; 12];
    let mut is_rep = [INIT_PROB; 12];
    let mut pos_slot = [[INIT_PROB; 64]; 4];
    let mut pos_special = [INIT_PROB; 115];
    let mut pos_align = [INIT_PROB; 16];
    let mut len_enc = LenEncoder::new();
    let mut lit_probs = vec![INIT_PROB; 0x300 * 8];
    let mut head = [u32::MAX; 4096];
    let mut prev = vec![u32::MAX; chunk.len()];
    let mut i = 0_usize;
    while i < chunk.len() {
        let ps = i & 3;
        let (best_len, best_dist) = find_greedy_match(chunk, i, &mut head, &mut prev);
        if best_len >= 3 {
            rc.encode_bit(&mut is_match[state][ps], 1);
            rc.encode_bit(&mut is_rep[state], 0);
            reps = [best_dist, reps[0], reps[1], reps[2]];
            len_enc.encode(&mut rc, ps, best_len - 2);
            state = if state < 7 { 7 } else { 10 };
            let slot = dist_pos_slot(best_dist);
            rc.encode_tree(&mut pos_slot[(best_len - 2).min(3)], 6, slot as u32);
            if slot >= 4 {
                let num_direct = ((slot >> 1) - 1) as u32;
                let base_dist = (2 | (slot & 1)) << num_direct;
                let extra = best_dist - base_dist;
                if slot < 14 {
                    rc.encode_reverse_tree(
                        &mut pos_special[base_dist - slot..],
                        num_direct,
                        extra as u32,
                    );
                } else {
                    rc.encode_direct((extra >> 4) as u32, num_direct - 4);
                    rc.encode_reverse_tree(&mut pos_align, 4, (extra & 0xf) as u32);
                }
            }
            for (j, slot) in prev.iter_mut().enumerate().take(i + best_len).skip(i + 1) {
                if j + 3 <= chunk.len() {
                    let h = hash3(chunk, j);
                    *slot = head[h];
                    head[h] = j as u32;
                }
            }
            i += best_len;
        } else {
            rc.encode_bit(&mut is_match[state][ps], 0);
            state = encode_literal(&mut rc, &mut lit_probs, chunk, i, state, reps[0]);
            i += 1;
        }
    }
    rc.finish()
}

/// Encodes `data` into a deterministic `O(N)` LZMA2 chunk sequence.
#[must_use]
pub fn lzma2_encode(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len() / 2 + 16);
    for chunk in data.chunks(CHUNK_LIMIT) {
        let comp = encode_lzma_chunk(chunk);
        if comp.len() + 6 < chunk.len() && comp.len() <= 65_536 {
            let u_m1 = chunk.len() - 1;
            let c_m1 = comp.len() - 1;
            let ctrl = 0xe0_u8 | (((u_m1 >> 16) & 0x1f) as u8);
            out.push(ctrl);
            out.extend_from_slice(&((u_m1 & 0xffff) as u16).to_be_bytes());
            out.extend_from_slice(&(c_m1 as u16).to_be_bytes());
            out.push(PROPS_DEFAULT);
            out.extend_from_slice(&comp);
        } else {
            let u_m1 = (chunk.len() - 1) as u16;
            out.push(0x01); // uncompressed chunk with dictionary reset
            out.extend_from_slice(&u_m1.to_be_bytes());
            out.extend_from_slice(chunk);
        }
    }
    out.push(0x00); // end of LZMA2 stream
    out
}
