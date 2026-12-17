//! Pure safe-Rust LZMA1/LZMA2 range decoder for `.xz` streams (`v1.0.4`).

#![forbid(unsafe_code)]

use super::limits::{ArchiveError, ArchiveLimits};

const LAYER: &str = "lzma2";
const NUM_STATES: usize = 12;
const NUM_POS_STATES_MAX: usize = 16;
const INIT_PROB: u16 = 1024;

pub(crate) struct RangeDecoder<'a> {
    data: &'a [u8],
    pos: usize,
    range: u32,
    code: u32,
}

impl<'a> RangeDecoder<'a> {
    fn new(data: &'a [u8]) -> Result<Self, ArchiveError> {
        if data.len() < 5 {
            return Err(lzma2_trunc(0));
        }
        if data[0] != 0 {
            return Err(lzma2_corrupt(
                0,
                "LZMA range coder leading byte must be zero",
            ));
        }
        let code = u32::from_be_bytes([data[1], data[2], data[3], data[4]]);
        Ok(Self {
            data,
            pos: 5,
            range: u32::MAX,
            code,
        })
    }

    fn normalize(&mut self) -> Result<(), ArchiveError> {
        if self.range < 0x0100_0000 {
            let b = get_byte(self.data, self.pos)?;
            self.pos += 1;
            self.range <<= 8;
            self.code = (self.code << 8) | u32::from(b);
        }
        Ok(())
    }

    fn decode_bit(&mut self, prob: &mut u16) -> Result<u32, ArchiveError> {
        let p = u32::from(*prob);
        let bound = (self.range >> 11) * p;
        let bit = if self.code < bound {
            self.range = bound;
            *prob = (*prob).wrapping_add((2048 - *prob) >> 5);
            0
        } else {
            self.range -= bound;
            self.code -= bound;
            *prob = (*prob).wrapping_sub(*prob >> 5);
            1
        };
        self.normalize()?;
        Ok(bit)
    }

    fn decode_tree(&mut self, probs: &mut [u16], bits: u32) -> Result<u32, ArchiveError> {
        let mut m = 1_usize;
        for _ in 0..bits {
            let b = self.decode_bit(&mut probs[m])? as usize;
            m = (m << 1) | b;
        }
        Ok((m - (1 << bits)) as u32)
    }

    fn decode_reverse_tree(&mut self, probs: &mut [u16], bits: u32) -> Result<u32, ArchiveError> {
        let mut m = 1_usize;
        let mut sym = 0_u32;
        for i in 0..bits {
            let b = self.decode_bit(&mut probs[m - 1])?;
            m = (m << 1) | (b as usize);
            sym |= b << i;
        }
        Ok(sym)
    }

    fn decode_direct(&mut self, bits: u32) -> Result<u32, ArchiveError> {
        let mut res = 0_u32;
        for _ in 0..bits {
            self.range >>= 1;
            let bit = if self.code >= self.range {
                self.code -= self.range;
                1
            } else {
                0
            };
            res = (res << 1) | bit;
            self.normalize()?;
        }
        Ok(res)
    }
}

struct LenDecoder {
    choice: u16,
    choice2: u16,
    low: [[u16; 8]; NUM_POS_STATES_MAX],
    mid: [[u16; 8]; NUM_POS_STATES_MAX],
    high: [u16; 256],
}

impl LenDecoder {
    const fn new() -> Self {
        Self {
            choice: INIT_PROB,
            choice2: INIT_PROB,
            low: [[INIT_PROB; 8]; NUM_POS_STATES_MAX],
            mid: [[INIT_PROB; 8]; NUM_POS_STATES_MAX],
            high: [INIT_PROB; 256],
        }
    }

    fn decode(&mut self, rc: &mut RangeDecoder<'_>, ps: usize) -> Result<usize, ArchiveError> {
        if rc.decode_bit(&mut self.choice)? == 0 {
            Ok(rc.decode_tree(&mut self.low[ps], 3)? as usize)
        } else if rc.decode_bit(&mut self.choice2)? == 0 {
            Ok(8 + rc.decode_tree(&mut self.mid[ps], 3)? as usize)
        } else {
            Ok(16 + rc.decode_tree(&mut self.high, 8)? as usize)
        }
    }
}

struct LzmaState {
    lc: u32,
    lp: u32,
    pb: u32,
    state: usize,
    reps: [usize; 4],
    is_match: [[u16; NUM_POS_STATES_MAX]; NUM_STATES],
    is_rep: [u16; NUM_STATES],
    is_rep_g0: [u16; NUM_STATES],
    is_rep_g1: [u16; NUM_STATES],
    is_rep_g2: [u16; NUM_STATES],
    is_rep0_long: [[u16; NUM_POS_STATES_MAX]; NUM_STATES],
    pos_slot: [[u16; 64]; 4],
    pos_special: [u16; 115],
    pos_align: [u16; 16],
    len_dec: LenDecoder,
    rep_len_dec: LenDecoder,
    lit_probs: Vec<u16>,
}

impl LzmaState {
    fn new(lc: u32, lp: u32, pb: u32) -> Self {
        let lit_len = 0x300_usize << (lc + lp);
        Self {
            lc,
            lp,
            pb,
            state: 0,
            reps: [0; 4],
            is_match: [[INIT_PROB; NUM_POS_STATES_MAX]; NUM_STATES],
            is_rep: [INIT_PROB; NUM_STATES],
            is_rep_g0: [INIT_PROB; NUM_STATES],
            is_rep_g1: [INIT_PROB; NUM_STATES],
            is_rep_g2: [INIT_PROB; NUM_STATES],
            is_rep0_long: [[INIT_PROB; NUM_POS_STATES_MAX]; NUM_STATES],
            pos_slot: [[INIT_PROB; 64]; 4],
            pos_special: [INIT_PROB; 115],
            pos_align: [INIT_PROB; 16],
            len_dec: LenDecoder::new(),
            rep_len_dec: LenDecoder::new(),
            lit_probs: vec![INIT_PROB; lit_len],
        }
    }

    fn reset_state(&mut self) {
        self.state = 0;
        self.reps = [0; 4];
        self.is_match = [[INIT_PROB; NUM_POS_STATES_MAX]; NUM_STATES];
        self.is_rep = [INIT_PROB; NUM_STATES];
        self.is_rep_g0 = [INIT_PROB; NUM_STATES];
        self.is_rep_g1 = [INIT_PROB; NUM_STATES];
        self.is_rep_g2 = [INIT_PROB; NUM_STATES];
        self.is_rep0_long = [[INIT_PROB; NUM_POS_STATES_MAX]; NUM_STATES];
        self.pos_slot = [[INIT_PROB; 64]; 4];
        self.pos_special = [INIT_PROB; 115];
        self.pos_align = [INIT_PROB; 16];
        self.len_dec = LenDecoder::new();
        self.rep_len_dec = LenDecoder::new();
        self.lit_probs.fill(INIT_PROB);
    }

    fn set_props(&mut self, props: u8) -> Result<(), ArchiveError> {
        if props >= 225 {
            return Err(lzma2_corrupt(0, "LZMA properties byte >= 225"));
        }
        let lc = u32::from(props % 9);
        let rem = props / 9;
        let lp = u32::from(rem % 5);
        let pb = u32::from(rem / 5);
        if lc + lp > 4 {
            return Err(lzma2_corrupt(0, "LZMA2 requires lc + lp <= 4"));
        }
        self.lc = lc;
        self.lp = lp;
        self.pb = pb;
        self.lit_probs = vec![INIT_PROB; 0x300_usize << (lc + lp)];
        self.reset_state();
        Ok(())
    }

    fn decode_literal(
        &mut self,
        rc: &mut RangeDecoder<'_>,
        out: &[u8],
        dict_start: usize,
    ) -> Result<u8, ArchiveError> {
        let local_pos = out.len() - dict_start;
        let prev = if local_pos > 0 { out[out.len() - 1] } else { 0 };
        let lp_mask = (1_usize << self.lp) - 1;
        let lit_idx = ((local_pos & lp_mask) << self.lc) + (usize::from(prev) >> (8 - self.lc));
        let probs = &mut self.lit_probs[lit_idx * 0x300..(lit_idx + 1) * 0x300];
        let mut sym = 1_usize;
        if self.state >= 7 {
            let dist = self.reps[0].saturating_add(1);
            let mut match_b = if dist <= local_pos {
                out[out.len() - dist]
            } else {
                0
            };
            while sym < 0x100 {
                let mbit = usize::from((match_b >> 7) & 1);
                match_b <<= 1;
                let bit = rc.decode_bit(&mut probs[((1 + mbit) << 8) + sym])? as usize;
                sym = (sym << 1) | bit;
                if mbit != bit {
                    break;
                }
            }
        }
        while sym < 0x100 {
            let bit = rc.decode_bit(&mut probs[sym])? as usize;
            sym = (sym << 1) | bit;
        }
        self.state = if self.state < 4 {
            0
        } else if self.state < 10 {
            self.state - 3
        } else {
            self.state - 6
        };
        Ok((sym - 0x100) as u8)
    }

    fn decode_distance(
        &mut self,
        rc: &mut RangeDecoder<'_>,
        match_len: usize,
    ) -> Result<usize, ArchiveError> {
        let lps = (match_len - 2).min(3);
        let slot = rc.decode_tree(&mut self.pos_slot[lps], 6)? as usize;
        if slot < 4 {
            return Ok(slot);
        }
        let num_direct = ((slot >> 1) - 1) as u32;
        let mut dist = ((2 | (slot & 1)) as u64) << num_direct;
        if slot < 14 {
            let base = (dist as usize) - slot;
            dist += u64::from(rc.decode_reverse_tree(&mut self.pos_special[base..], num_direct)?);
        } else {
            dist += u64::from(rc.decode_direct(num_direct - 4)?) << 4;
            dist += u64::from(rc.decode_reverse_tree(&mut self.pos_align, 4)?);
        }
        if dist >= u64::from(u32::MAX) {
            return Err(lzma2_corrupt(
                rc.pos,
                "LZMA distance overflow or EOS sentinel",
            ));
        }
        Ok(dist as usize)
    }

    fn decode_rep(
        &mut self,
        rc: &mut RangeDecoder<'_>,
        ps: usize,
    ) -> Result<Option<usize>, ArchiveError> {
        if rc.decode_bit(&mut self.is_rep_g0[self.state])? == 0 {
            if rc.decode_bit(&mut self.is_rep0_long[self.state][ps])? == 0 {
                self.state = if self.state < 7 { 9 } else { 11 };
                return Ok(None);
            }
        } else {
            let dist = if rc.decode_bit(&mut self.is_rep_g1[self.state])? == 0 {
                self.reps[1]
            } else {
                let d = if rc.decode_bit(&mut self.is_rep_g2[self.state])? == 0 {
                    self.reps[2]
                } else {
                    let d3 = self.reps[3];
                    self.reps[3] = self.reps[2];
                    d3
                };
                self.reps[2] = self.reps[1];
                d
            };
            self.reps[1] = self.reps[0];
            self.reps[0] = dist;
        }
        let len = self.rep_len_dec.decode(rc, ps)? + 2;
        self.state = if self.state < 7 { 8 } else { 11 };
        Ok(Some(len))
    }

    fn decode_chunk(
        &mut self,
        comp: &[u8],
        uncomp_size: usize,
        dict_start: usize,
        out: &mut Vec<u8>,
        total_in: u64,
        limits: &ArchiveLimits,
    ) -> Result<(), ArchiveError> {
        let mut rc = RangeDecoder::new(comp)?;
        let target_len = out.len() + uncomp_size;
        let pb_mask = (1_usize << self.pb) - 1;
        while out.len() < target_len {
            let ps = (out.len() - dict_start) & pb_mask;
            if rc.decode_bit(&mut self.is_match[self.state][ps])? == 0 {
                limits.check_output(LAYER, total_in, out.len() as u64 + 1)?;
                let b = self.decode_literal(&mut rc, out, dict_start)?;
                out.push(b);
                continue;
            }
            let len = if rc.decode_bit(&mut self.is_rep[self.state])? == 1 {
                self.decode_rep(&mut rc, ps)?.unwrap_or(1)
            } else {
                self.reps = [0, self.reps[0], self.reps[1], self.reps[2]];
                let l = self.len_dec.decode(&mut rc, ps)? + 2;
                self.state = if self.state < 7 { 7 } else { 10 };
                self.reps[0] = self.decode_distance(&mut rc, l)?;
                l
            };
            let dist = self.reps[0].saturating_add(1);
            if dist > out.len() - dict_start || out.len() + len > target_len {
                return Err(lzma2_corrupt(rc.pos, "LZMA match out of range"));
            }
            limits.check_output(LAYER, total_in, (out.len() + len) as u64)?;
            for _ in 0..len {
                let b = out[out.len() - dist];
                out.push(b);
            }
        }
        if rc.code != 0 || rc.pos != comp.len() {
            return Err(lzma2_corrupt(
                rc.pos,
                "LZMA range coder trailing bytes or non-zero residual",
            ));
        }
        Ok(())
    }
}

fn get_byte(data: &[u8], pos: usize) -> Result<u8, ArchiveError> {
    data.get(pos).copied().ok_or(ArchiveError::Truncated {
        layer: LAYER,
        at: pos as u64,
    })
}

fn get_slice(data: &[u8], start: usize, end: usize) -> Result<&[u8], ArchiveError> {
    data.get(start..end).ok_or(ArchiveError::Truncated {
        layer: LAYER,
        at: start as u64,
    })
}

fn read_lzma2_uncompressed(
    data: &[u8],
    pos: &mut usize,
    total_in: u64,
    out: &mut Vec<u8>,
    limits: &ArchiveLimits,
) -> Result<(), ArchiveError> {
    let hdr = get_slice(data, *pos, pos.saturating_add(2))?;
    *pos += 2;
    let len = usize::from(u16::from_be_bytes([hdr[0], hdr[1]])) + 1;
    let end = pos.saturating_add(len);
    let slice = get_slice(data, *pos, end)?;
    limits.check_output(LAYER, total_in, (out.len() + len) as u64)?;
    out.extend_from_slice(slice);
    *pos = end;
    Ok(())
}

fn lzma2_corrupt(at: usize, why: &'static str) -> ArchiveError {
    ArchiveError::corrupt(LAYER, at as u64, why)
}

fn lzma2_trunc(at: usize) -> ArchiveError {
    ArchiveError::truncated(LAYER, at as u64)
}

struct Lzma2Cursor {
    pos: usize,
    dict_start: usize,
    has_props: bool,
    need_reset: bool,
}

fn decode_lzma2_comp(
    ctrl: u8,
    data: &[u8],
    cur: &mut Lzma2Cursor,
    state: &mut LzmaState,
    out: &mut Vec<u8>,
    total_in: u64,
    limits: &ArchiveLimits,
) -> Result<(), ArchiveError> {
    let hdr = get_slice(data, cur.pos, cur.pos.saturating_add(4))?;
    cur.pos += 4;
    let uncomp_size = (((usize::from(ctrl & 0x1f)) << 16)
        | usize::from(u16::from_be_bytes([hdr[0], hdr[1]])))
        + 1;
    let comp_size = usize::from(u16::from_be_bytes([hdr[2], hdr[3]])) + 1;
    let reset_level = (ctrl >> 5) & 3;
    if reset_level == 3 {
        cur.dict_start = out.len();
        cur.need_reset = false;
    } else if cur.need_reset {
        return Err(lzma2_corrupt(
            cur.pos - 5,
            "LZMA2 compressed chunk missing initial dict reset",
        ));
    }
    if reset_level >= 2 {
        let props = get_byte(data, cur.pos)?;
        cur.pos += 1;
        state.set_props(props)?;
        cur.has_props = true;
    } else if !cur.has_props {
        return Err(lzma2_corrupt(
            cur.pos,
            "LZMA2 compressed chunk missing initial properties",
        ));
    } else if reset_level == 1 {
        state.reset_state();
    }
    let end = cur.pos.saturating_add(comp_size);
    let comp = get_slice(data, cur.pos, end)?;
    cur.pos = end;
    state.decode_chunk(comp, uncomp_size, cur.dict_start, out, total_in, limits)
}

/// Decodes an LZMA2 chunk sequence, returning `(output, bytes_consumed)`.
pub fn lzma2_decode_with_consumed(
    data: &[u8],
    total_in: u64,
    limits: &ArchiveLimits,
) -> Result<(Vec<u8>, usize), ArchiveError> {
    let mut out = Vec::new();
    let mut state = LzmaState::new(3, 0, 2);
    let mut cur = Lzma2Cursor {
        pos: 0,
        dict_start: 0,
        has_props: false,
        need_reset: true,
    };
    loop {
        let ctrl = get_byte(data, cur.pos)?;
        cur.pos += 1;
        if ctrl == 0x00 {
            return Ok((out, cur.pos));
        }
        if ctrl == 0x01 || ctrl == 0x02 {
            if ctrl == 0x01 {
                cur.dict_start = out.len();
                cur.need_reset = false;
            } else if cur.need_reset {
                return Err(lzma2_corrupt(
                    cur.pos - 1,
                    "LZMA2 chunk without initial dict reset",
                ));
            }
            read_lzma2_uncompressed(data, &mut cur.pos, total_in, &mut out, limits)?;
        } else if ctrl < 0x80 {
            return Err(lzma2_corrupt(cur.pos - 1, "invalid LZMA2 control byte"));
        } else {
            decode_lzma2_comp(ctrl, data, &mut cur, &mut state, &mut out, total_in, limits)?;
        }
    }
}
