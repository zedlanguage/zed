//! Exact zero-dependency Unicode 17.0.0 NFC validator (UAX #15).
//!
//! Pure ASCII inputs take a single-pass byte scan with zero heap allocation.
//! Non-ASCII inputs run exact UAX #15 canonical decomposition, canonical
//! combining-class sorting, and canonical recomposition only on segments
//! containing combining marks or backward-composable starters.

use std::cmp::Ordering;

use super::nfc_tables::{
    CANON_COMP_HEX, CANON_DECOMP_IDX_HEX, CCC_RANGES_HEX, NFC_NON_BOUNDARY_CCC0_HEX, NFC_QC_NO_HEX,
};

const HANGUL_S_BASE: u32 = 0xAC00;
const HANGUL_S_END: u32 = 0xD7A3;
const HANGUL_L_BASE: u32 = 0x1100;
const HANGUL_L_END: u32 = 0x1112;
const HANGUL_V_BASE: u32 = 0x1161;
const HANGUL_V_END: u32 = 0x1175;
const HANGUL_T_BASE: u32 = 0x11A7;
const HANGUL_T_FIRST: u32 = 0x11A8;
const HANGUL_T_END: u32 = 0x11C2;
const HANGUL_V_COUNT: u32 = 21;
const HANGUL_T_COUNT: u32 = 28;
const HANGUL_N_COUNT: u32 = HANGUL_V_COUNT * HANGUL_T_COUNT;

/// Returns `(start, end)` byte spans of all non-NFC clusters in `src`,
/// offset by `base_offset`. Empty iff `src` is strictly Unicode NFC.
pub(super) fn find_non_nfc_spans(src: &str, base_offset: usize) -> Vec<(usize, usize)> {
    let Some(first_non_ascii) = src.bytes().position(|b| b >= 0x80) else {
        return Vec::new();
    };
    let scan_start = first_non_ascii.saturating_sub(1);
    let mut bad = Vec::new();
    let mut seg = NfcSegment::new(scan_start);

    for (rel_pos, ch) in src[scan_start..].char_indices() {
        let abs_pos = scan_start + rel_pos;
        let abs_end = abs_pos + ch.len_utf8();
        let cp = ch as u32;
        if cp < 0x80 {
            seg.flush_into(base_offset, &mut bad);
            seg.reset(cp, abs_pos, abs_end, false);
            continue;
        }
        let qc_no = is_qc_no(cp);
        let is_boundary = combining_class(cp) == 0 && !is_non_boundary_ccc0(cp);
        if is_boundary {
            seg.flush_into(base_offset, &mut bad);
            seg.reset(cp, abs_pos, abs_end, qc_no);
        } else {
            seg.extend(cp, abs_pos, abs_end, qc_no);
        }
    }
    seg.flush_into(base_offset, &mut bad);
    bad
}

struct NfcSegment {
    chars: Vec<u32>,
    start: usize,
    end: usize,
    needs_check: bool,
    has_qc_no: bool,
}

impl NfcSegment {
    fn new(pos: usize) -> Self {
        Self {
            chars: Vec::new(),
            start: pos,
            end: pos,
            needs_check: false,
            has_qc_no: false,
        }
    }

    fn reset(&mut self, cp: u32, start: usize, end: usize, qc_no: bool) {
        self.chars.clear();
        self.chars.push(cp);
        self.start = start;
        self.end = end;
        self.needs_check = false;
        self.has_qc_no = qc_no;
    }

    fn extend(&mut self, cp: u32, start: usize, end: usize, qc_no: bool) {
        if self.chars.is_empty() {
            self.start = start;
        }
        self.chars.push(cp);
        self.end = end;
        self.needs_check = true;
        self.has_qc_no |= qc_no;
    }

    fn flush_into(&self, base_offset: usize, bad: &mut Vec<(usize, usize)>) {
        if self.has_qc_no || (self.needs_check && !segment_is_nfc(&self.chars)) {
            bad.push((base_offset + self.start, base_offset + self.end));
        }
    }
}

fn segment_is_nfc(seg: &[u32]) -> bool {
    let mut nfd = Vec::with_capacity(seg.len() * 2);
    for &cp in seg {
        decompose_to_nfd(cp, &mut nfd);
    }

    // Canonical ordering: stably sort each contiguous run of combining marks (CCC > 0).
    let mut i = 0;
    while i < nfd.len() {
        if combining_class(nfd[i]) == 0 {
            i += 1;
            continue;
        }
        let run_start = i;
        while i < nfd.len() && combining_class(nfd[i]) != 0 {
            i += 1;
        }
        nfd[run_start..i].sort_by_key(|&c| combining_class(c));
    }

    // Canonical composition (UAX #15 D117).
    let mut out = Vec::with_capacity(nfd.len());
    let mut starter_pos: Option<usize> = None;
    let mut last_ccc = 0u8;
    for cp in nfd {
        let ccc = combining_class(cp);
        if let Some(sp) = starter_pos
            && (last_ccc == 0 || last_ccc < ccc)
            && let Some(composed) = compose_pair(out[sp], cp)
        {
            out[sp] = composed;
            continue;
        }
        if ccc == 0 {
            starter_pos = Some(out.len());
            last_ccc = 0;
        } else {
            last_ccc = ccc;
        }
        out.push(cp);
    }

    out.as_slice() == seg
}

fn decompose_to_nfd(cp: u32, out: &mut Vec<u32>) {
    if (HANGUL_S_BASE..=HANGUL_S_END).contains(&cp) {
        let s = cp - HANGUL_S_BASE;
        out.push(HANGUL_L_BASE + s / HANGUL_N_COUNT);
        out.push(HANGUL_V_BASE + (s % HANGUL_N_COUNT) / HANGUL_T_COUNT);
        let t = s % HANGUL_T_COUNT;
        if t > 0 {
            out.push(HANGUL_T_BASE + t);
        }
        return;
    }
    let mut stack = vec![cp];
    while let Some(cur) = stack.pop() {
        if let Some((a, b)) = lookup_decomp(cur) {
            stack.push(b);
            stack.push(a);
        } else {
            out.push(cur);
        }
    }
}

fn compose_pair(a: u32, b: u32) -> Option<u32> {
    if (HANGUL_L_BASE..=HANGUL_L_END).contains(&a) && (HANGUL_V_BASE..=HANGUL_V_END).contains(&b) {
        let l = a - HANGUL_L_BASE;
        let v = b - HANGUL_V_BASE;
        return Some(HANGUL_S_BASE + (l * HANGUL_V_COUNT + v) * HANGUL_T_COUNT);
    }
    if (HANGUL_S_BASE..=HANGUL_S_END).contains(&a)
        && (a - HANGUL_S_BASE).is_multiple_of(HANGUL_T_COUNT)
        && (HANGUL_T_FIRST..=HANGUL_T_END).contains(&b)
    {
        return Some(a + (b - HANGUL_T_BASE));
    }
    let count = CANON_COMP_HEX.len() / 18;
    let mut lo = 0usize;
    let mut hi = count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let rec = &CANON_COMP_HEX[mid * 18..(mid + 1) * 18];
        let key = (hex_u32(&rec[0..6]), hex_u32(&rec[6..12]));
        match key.cmp(&(a, b)) {
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return Some(hex_u32(&rec[12..18])),
        }
    }
    None
}

fn lookup_decomp(cp: u32) -> Option<(u32, u32)> {
    let count = CANON_DECOMP_IDX_HEX.len() / 4;
    let mut lo = 0usize;
    let mut hi = count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let idx = hex_u32(&CANON_DECOMP_IDX_HEX[mid * 4..(mid + 1) * 4]) as usize;
        let rec = &CANON_COMP_HEX[idx * 18..(idx + 1) * 18];
        let composed = hex_u32(&rec[12..18]);
        match composed.cmp(&cp) {
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return Some((hex_u32(&rec[0..6]), hex_u32(&rec[6..12]))),
        }
    }
    None
}

fn is_qc_no(cp: u32) -> bool {
    let count = NFC_QC_NO_HEX.len() / 12;
    let mut lo = 0usize;
    let mut hi = count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let rec = &NFC_QC_NO_HEX[mid * 12..(mid + 1) * 12];
        let start = hex_u32(&rec[0..6]);
        let end = hex_u32(&rec[6..12]);
        if cp < start {
            hi = mid;
        } else if cp > end {
            lo = mid + 1;
        } else {
            return true;
        }
    }
    false
}

fn combining_class(cp: u32) -> u8 {
    let count = CCC_RANGES_HEX.len() / 14;
    let mut lo = 0usize;
    let mut hi = count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let rec = &CCC_RANGES_HEX[mid * 14..(mid + 1) * 14];
        let start = hex_u32(&rec[0..6]);
        let end = hex_u32(&rec[6..12]);
        if cp < start {
            hi = mid;
        } else if cp > end {
            lo = mid + 1;
        } else {
            return hex_u32(&rec[12..14]) as u8;
        }
    }
    0
}

fn is_non_boundary_ccc0(cp: u32) -> bool {
    if (HANGUL_V_BASE..=HANGUL_V_END).contains(&cp) || (HANGUL_T_FIRST..=HANGUL_T_END).contains(&cp)
    {
        return true;
    }
    let count = NFC_NON_BOUNDARY_CCC0_HEX.len() / 6;
    let mut lo = 0usize;
    let mut hi = count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let val = hex_u32(&NFC_NON_BOUNDARY_CCC0_HEX[mid * 6..(mid + 1) * 6]);
        match val.cmp(&cp) {
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return true,
        }
    }
    false
}

fn hex_u32(bytes: &[u8]) -> u32 {
    let mut acc = 0u32;
    for &b in bytes {
        let digit = if b <= b'9' { b - b'0' } else { b - b'A' + 10 };
        acc = (acc << 4) | u32::from(digit);
    }
    acc
}
