//! Exact zero-dependency Unicode UAX #15 normalization (`NFC`, `NFD`, `NFKC`, `NFKD`)
//! with an `O(n)` zero-copy ASCII fast path, algorithmic Hangul syllable decomposition and
//! composition (`U+AC00..=U+D7A3`), algorithmic fullwidth ASCII compatibility mapping
//! (`U+FF01..=U+FF5E`), Canonical Combining Class (CCC) ordering, and binary-searched
//! canonical/compatibility decomposition and primary composite tables.

#![forbid(unsafe_code)]

use std::borrow::Cow;

use crate::unicode_norm_tables::{CANON_COMP, CANON_DECOMP, CCC_TABLE, COMPAT_DECOMP};

/// Unicode UAX #15 normalization form selector.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NormForm {
    /// Canonical Decomposition followed by Canonical Composition (`s::nfc`).
    Nfc,
    /// Canonical Decomposition (`s::nfd`).
    Nfd,
    /// Compatibility Decomposition followed by Canonical Composition (`s::nfkc`).
    Nfkc,
    /// Compatibility Decomposition (`s::nfkd`).
    Nfkd,
}

/// First precomposed Hangul syllable (`U+AC00`).
const HANGUL_S_BASE: u32 = 0xAC00;
/// First Hangul leading jamo (`U+1100`).
const HANGUL_L_BASE: u32 = 0x1100;
/// First Hangul vowel jamo (`U+1161`).
const HANGUL_V_BASE: u32 = 0x1161;
/// Base for Hangul trailing jamo (`U+11A7`, offset by 1 for `T > 0`).
const HANGUL_T_BASE: u32 = 0x11A7;
/// Number of Hangul leading jamo (`19`).
const HANGUL_L_COUNT: u32 = 19;
/// Number of Hangul vowel jamo (`21`).
const HANGUL_V_COUNT: u32 = 21;
/// Number of Hangul trailing jamo slots including none (`28`).
const HANGUL_T_COUNT: u32 = 28;
/// Number of vowel x trailing combinations per leading jamo (`21 * 28 = 588`).
const HANGUL_N_COUNT: u32 = HANGUL_V_COUNT * HANGUL_T_COUNT;
/// Total number of precomposed Hangul syllables (`19 * 588 = 11172`).
const HANGUL_S_COUNT: u32 = HANGUL_L_COUNT * HANGUL_N_COUNT;
/// First fullwidth ASCII codepoint (`U+FF01`, `'!'`).
const FULLWIDTH_START: u32 = 0xFF01;
/// Last fullwidth ASCII codepoint (`U+FF5E`, `'~'`).
const FULLWIDTH_END: u32 = 0xFF5E;
/// Offset subtracting fullwidth ASCII into printable ASCII (`0xFEE0`).
const FULLWIDTH_OFFSET: u32 = 0xFEE0;

/// Normalizes UTF-8 string `s` into `form`, borrowing `s` zero-copy when pure ASCII.
#[must_use]
pub fn normalize_str(s: &str, form: NormForm) -> Cow<'_, str> {
    if s.is_ascii() {
        return Cow::Borrowed(s);
    }
    let compat = matches!(form, NormForm::Nfkc | NormForm::Nfkd);
    let compose = matches!(form, NormForm::Nfc | NormForm::Nfkc);
    let mut buf: Vec<u32> = Vec::with_capacity(s.len());
    for ch in s.chars() {
        decompose_scalar(ch as u32, compat, &mut buf);
    }
    canonical_order(&mut buf);
    if compose {
        canonical_compose(&mut buf);
    }
    let mut out = String::with_capacity(buf.len());
    for cp in buf {
        if let Some(c) = char::from_u32(cp) {
            out.push(c);
        }
    }
    if out == s {
        return Cow::Borrowed(s);
    }
    Cow::Owned(out)
}

/// Returns the Canonical Combining Class (`0..=255`) for Unicode scalar `cp`.
#[must_use]
pub fn canonical_combining_class(cp: u32) -> u8 {
    CCC_TABLE
        .binary_search_by_key(&cp, |&(k, _)| k)
        .map_or(0, |idx| CCC_TABLE[idx].1)
}

fn decompose_scalar(cp: u32, compat: bool, out: &mut Vec<u32>) {
    if let Some(s_idx) = cp.checked_sub(HANGUL_S_BASE)
        && s_idx < HANGUL_S_COUNT
    {
        let l = HANGUL_L_BASE + s_idx / HANGUL_N_COUNT;
        let v = HANGUL_V_BASE + (s_idx % HANGUL_N_COUNT) / HANGUL_T_COUNT;
        let t = s_idx % HANGUL_T_COUNT;
        out.push(l);
        out.push(v);
        if t > 0 {
            out.push(HANGUL_T_BASE + t);
        }
        return;
    }
    if compat && (FULLWIDTH_START..=FULLWIDTH_END).contains(&cp) {
        out.push(cp - FULLWIDTH_OFFSET);
        return;
    }
    if let Ok(idx) = CANON_DECOMP.binary_search_by_key(&cp, |&(k, _, _)| k) {
        let (_, first, second) = CANON_DECOMP[idx];
        decompose_scalar(first, compat, out);
        if second != 0 {
            decompose_scalar(second, compat, out);
        }
        return;
    }
    if compat && let Ok(idx) = COMPAT_DECOMP.binary_search_by_key(&cp, |&(k, _)| k) {
        for &part in &COMPAT_DECOMP[idx].1 {
            if part == 0 {
                break;
            }
            decompose_scalar(part, compat, out);
        }
        return;
    }
    out.push(cp);
}

fn canonical_order(buf: &mut [u32]) {
    let mut i = 1usize;
    while i < buf.len() {
        let ccc = canonical_combining_class(buf[i]);
        if ccc == 0 {
            i += 1;
            continue;
        }
        let mut j = i;
        while j > 0 {
            let prev_ccc = canonical_combining_class(buf[j - 1]);
            if prev_ccc == 0 || prev_ccc <= ccc {
                break;
            }
            buf.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }
}

fn compose_pair(starter: u32, ch: u32) -> Option<u32> {
    if let Some(l_idx) = starter.checked_sub(HANGUL_L_BASE)
        && l_idx < HANGUL_L_COUNT
        && let Some(v_idx) = ch.checked_sub(HANGUL_V_BASE)
        && v_idx < HANGUL_V_COUNT
    {
        return Some(HANGUL_S_BASE + (l_idx * HANGUL_V_COUNT + v_idx) * HANGUL_T_COUNT);
    }
    if let Some(s_idx) = starter.checked_sub(HANGUL_S_BASE)
        && s_idx < HANGUL_S_COUNT
        && s_idx.is_multiple_of(HANGUL_T_COUNT)
        && let Some(t_idx) = ch.checked_sub(HANGUL_T_BASE)
        && t_idx > 0
        && t_idx < HANGUL_T_COUNT
    {
        return Some(starter + t_idx);
    }
    CANON_COMP
        .binary_search_by_key(&(starter, ch), |&(a, b, _)| (a, b))
        .ok()
        .map(|idx| CANON_COMP[idx].2)
}

fn canonical_compose(buf: &mut Vec<u32>) {
    if buf.len() < 2 {
        return;
    }
    let mut starter_idx: Option<usize> = if canonical_combining_class(buf[0]) == 0 {
        Some(0)
    } else {
        None
    };
    let mut last_ccc = canonical_combining_class(buf[0]);
    let mut write_idx = 1usize;
    for read_idx in 1..buf.len() {
        let ch = buf[read_idx];
        let ccc = canonical_combining_class(ch);
        if let Some(s_idx) = starter_idx
            && (last_ccc == 0 || last_ccc < ccc)
            && let Some(comp) = compose_pair(buf[s_idx], ch)
        {
            buf[s_idx] = comp;
            continue;
        }
        if ccc == 0 {
            starter_idx = Some(write_idx);
        }
        last_ccc = ccc;
        buf[write_idx] = ch;
        write_idx += 1;
    }
    buf.truncate(write_idx);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ascii_fast_path_is_borrowed_zero_copy() {
        let s = "hello, world! 0123456789";
        for form in [NormForm::Nfc, NormForm::Nfd, NormForm::Nfkc, NormForm::Nfkd] {
            let out = normalize_str(s, form);
            assert!(matches!(out, Cow::Borrowed(_)));
            assert_eq!(out.as_ref(), s);
        }
    }

    #[test]
    fn uax15_cases_hangul_ccc_ligatures_singletons_and_idempotence() {
        let cases = [
            (
                "caf\u{00E9}",
                "caf\u{00E9}",
                "cafe\u{0301}",
                "caf\u{00E9}",
                "cafe\u{0301}",
            ),
            (
                "cafe\u{0301}",
                "caf\u{00E9}",
                "cafe\u{0301}",
                "caf\u{00E9}",
                "cafe\u{0301}",
            ),
            ("\u{FB01}le", "\u{FB01}le", "\u{FB01}le", "file", "file"),
            (
                "\u{D55C}\u{AE00}",
                "\u{D55C}\u{AE00}",
                "\u{1112}\u{1161}\u{11AB}\u{1100}\u{1173}\u{11AF}",
                "\u{D55C}\u{AE00}",
                "\u{1112}\u{1161}\u{11AB}\u{1100}\u{1173}\u{11AF}",
            ),
            (
                "e\u{0301}\u{0323}",
                "\u{1EB9}\u{0301}",
                "e\u{0323}\u{0301}",
                "\u{1EB9}\u{0301}",
                "e\u{0323}\u{0301}",
            ),
            ("\u{212B}", "\u{00C5}", "A\u{030A}", "\u{00C5}", "A\u{030A}"),
            (
                "\u{FF21}\u{FF22}\u{FF23}",
                "\u{FF21}\u{FF22}\u{FF23}",
                "\u{FF21}\u{FF22}\u{FF23}",
                "ABC",
                "ABC",
            ),
            ("2\u{00B2}", "2\u{00B2}", "2\u{00B2}", "22", "22"),
            (
                "\u{1EC7}",
                "\u{1EC7}",
                "e\u{0323}\u{0302}",
                "\u{1EC7}",
                "e\u{0323}\u{0302}",
            ),
        ];
        for (inp, nfc, nfd, nfkc, nfkd) in cases {
            assert_eq!(normalize_str(inp, NormForm::Nfc), nfc);
            assert_eq!(normalize_str(inp, NormForm::Nfd), nfd);
            assert_eq!(normalize_str(inp, NormForm::Nfkc), nfkc);
            assert_eq!(normalize_str(inp, NormForm::Nfkd), nfkd);
            // Idempotence across all 4 normalization forms.
            assert_eq!(normalize_str(nfc, NormForm::Nfc), nfc);
            assert_eq!(normalize_str(nfd, NormForm::Nfd), nfd);
            assert_eq!(normalize_str(nfkc, NormForm::Nfkc), nfkc);
            assert_eq!(normalize_str(nfkd, NormForm::Nfkd), nfkd);
        }
        // Combining mark leading without a starter exercises starter_idx = None.
        assert_eq!(normalize_str("\u{0301}a", NormForm::Nfc), "\u{0301}a");
        // Single non-ASCII scalar exercises buf.len() < 2.
        assert_eq!(normalize_str("\u{03B1}", NormForm::Nfc), "\u{03B1}");
        // Hangul LV without T trailing jamo exercises t == 0.
        assert_eq!(normalize_str("\u{AC00}", NormForm::Nfd), "\u{1100}\u{1161}");
        assert_eq!(normalize_str("\u{1100}\u{1161}", NormForm::Nfc), "\u{AC00}");
    }
}
