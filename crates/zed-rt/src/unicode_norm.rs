//! Exact zero-dependency Unicode UAX #15 normalization (`NFC`, `NFD`, `NFKC`, `NFKD`)
//! and `::chars` scalar view helpers for `zed-rt` runtime `ReadFacet` views (§9.1).
//!
//! Features an `O(N)` zero-copy ASCII fast path (`s.is_ascii() -> Cow::Borrowed(s)`) and
//! zero-copy rope reuse when already-normalized non-ASCII input matches its normalized form.

#![forbid(unsafe_code)]

use std::borrow::Cow;

use crate::abi_str::unicode_norm_tables::{CANON_COMP, CANON_DECOMP, CCC_TABLE, COMPAT_DECOMP};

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

/// Extracts the Unicode scalar values (`::chars` `ReadFacet` view) of UTF-8 string `s`.
#[must_use]
pub fn str_chars(s: &str) -> Vec<char> {
    s.chars().collect()
}

/// Normalizes UTF-8 string `s` into `form`, borrowing `s` zero-copy when pure ASCII
/// or already normalized.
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
    fn ascii_fast_path_and_already_normalized_zero_copy() {
        let ascii = "fast-ascii-path-0123456789";
        for form in [NormForm::Nfc, NormForm::Nfd, NormForm::Nfkc, NormForm::Nfkd] {
            assert!(matches!(normalize_str(ascii, form), Cow::Borrowed(_)));
            assert!(matches!(normalize_str("", form), Cow::Borrowed(_)));
        }
        let pre_nfc = "caf\u{00E9}-\u{D55C}\u{AE00}-already-normalized";
        assert!(matches!(
            normalize_str(pre_nfc, NormForm::Nfc),
            Cow::Borrowed(_)
        ));
        assert!(matches!(
            normalize_str(pre_nfc, NormForm::Nfkc),
            Cow::Borrowed(_)
        ));
    }

    #[test]
    fn uax15_decompositions_compositions_hangul_and_ccc() {
        assert_eq!(normalize_str("cafe\u{0301}", NormForm::Nfc), "caf\u{00E9}");
        assert_eq!(normalize_str("caf\u{00E9}", NormForm::Nfd), "cafe\u{0301}");
        assert_eq!(normalize_str("\u{FB01}le", NormForm::Nfkc), "file");
        assert_eq!(normalize_str("\u{FB01}le", NormForm::Nfkd), "file");
        assert_eq!(
            normalize_str("\u{D55C}\u{AE00}", NormForm::Nfd),
            "\u{1112}\u{1161}\u{11AB}\u{1100}\u{1173}\u{11AF}"
        );
        assert_eq!(
            normalize_str(
                "\u{1112}\u{1161}\u{11AB}\u{1100}\u{1173}\u{11AF}",
                NormForm::Nfc
            ),
            "\u{D55C}\u{AE00}"
        );
        assert_eq!(normalize_str("\u{AC00}", NormForm::Nfd), "\u{1100}\u{1161}");
        assert_eq!(normalize_str("\u{1100}\u{1161}", NormForm::Nfc), "\u{AC00}");
        assert_eq!(
            normalize_str("e\u{0301}\u{0323}", NormForm::Nfc),
            "\u{1EB9}\u{0301}"
        );
        assert_eq!(
            normalize_str("e\u{0302}\u{0323}", NormForm::Nfc),
            normalize_str("e\u{0323}\u{0302}", NormForm::Nfc)
        );
        assert_eq!(
            normalize_str("e\u{0302}\u{0323}", NormForm::Nfc),
            "\u{1EC7}"
        );
        assert_eq!(normalize_str("\u{212B}", NormForm::Nfc), "\u{00C5}");
        assert_eq!(normalize_str("\u{FF21}\u{FF22}", NormForm::Nfkc), "AB");
        assert_eq!(normalize_str("\u{0301}a", NormForm::Nfc), "\u{0301}a");
        assert_eq!(normalize_str("\u{03B1}", NormForm::Nfc), "\u{03B1}");
        assert_eq!(canonical_combining_class('a' as u32), 0);
        assert_eq!(canonical_combining_class(0x0323), 220);
        assert_eq!(canonical_combining_class(0x0301), 230);
    }

    #[test]
    fn str_chars_and_idempotence() {
        assert_eq!(str_chars(""), Vec::<char>::new());
        assert_eq!(
            str_chars("caf\u{00E9}\u{1F600}"),
            vec!['c', 'a', 'f', '\u{00E9}', '\u{1F600}']
        );
        let sample = "cafe\u{0301} \u{FB01}le \u{D55C} e\u{0302}\u{0323} \u{FF21}";
        for form in [NormForm::Nfc, NormForm::Nfd, NormForm::Nfkc, NormForm::Nfkd] {
            let once = normalize_str(sample, form);
            let twice = normalize_str(&once, form);
            assert_eq!(once, twice);
            assert!(matches!(twice, Cow::Borrowed(_)));
        }
    }
}
