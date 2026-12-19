//! Categories 1 & 2 (40 programs): UAX #15 Unicode normalization ReadFacets
//! (`::chars`, `::codepoints`, `::nfc`, `::nfd`, `::nfkc`, `::nfkd`) covering
//! combining marks, CCC canonical reordering, Hangul syllable decomposition/composition,
//! compatibility ligatures, fullwidth NFKC, idempotence (`s::nfc::nfc == s::nfc`),
//! and the ASCII zero-copy fast path.

use super::prng::{FuzzProgram, SeedRng};

/// Category 1 (20 programs): UAX #15 Unicode normalization, combining marks,
/// Hangul syllables, compatibility ligatures, and idempotence laws.
pub fn generate_unicode_uax15_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w13_c1_unicode_uax15_{idx:02}");
        let source = match idx % 5 {
            0 => build_cafe_ligature_hangul_prog(rng),
            1 => build_ccc_reordering_prog(rng),
            2 => build_hangul_roundtrip_prog(rng),
            3 => build_fullwidth_nfkc_prog(rng),
            _ => build_idempotence_and_facets_prog(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat1_unicode_uax15_facets",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Category 2 (20 programs): ASCII zero-copy fast path across `::nfc`, `::nfd`,
/// `::nfkc`, `::nfkd`, `::chars`, `::codepoints`, and mixed ASCII/Unicode concatenation.
pub fn generate_unicode_ascii_fastpath_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w13_c2_unicode_ascii_{idx:02}");
        let source = match idx % 4 {
            0 => build_ascii_zero_copy_prog(rng),
            1 => build_ascii_chars_codepoints_prog(rng),
            2 => build_ascii_loop_idempotence_prog(rng),
            _ => build_mixed_ascii_unicode_concat_prog(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat2_unicode_ascii_fastpath",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn build_cafe_ligature_hangul_prog(rng: &mut SeedRng) -> String {
    let _rlen = rng.range_usize(2, 5);
    let prefix = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(2, 5);
    let suffix = rng.ascii_word(_rlen);
    format!(
        r#"main() -> int {{
  s = "{prefix} cafe\u{{0301}} \u{{FB01}}le \u{{D55C}} {suffix}";
  nfc = s::nfc;
  nfd = s::nfd;
  nfkc = s::nfkc;
  nfkd = s::nfkd;
  ok1 = if nfc == "{prefix} caf\u{{00E9}} \u{{FB01}}le \u{{D55C}} {suffix}" then 1 else 0;
  ok2 = if nfd == "{prefix} cafe\u{{0301}} \u{{FB01}}le \u{{1112}}\u{{1161}}\u{{11AB}} {suffix}" then 1 else 0;
  ok3 = if nfkc == "{prefix} caf\u{{00E9}} file \u{{D55C}} {suffix}" then 1 else 0;
  ok4 = if nfkd == "{prefix} cafe\u{{0301}} file \u{{1112}}\u{{1161}}\u{{11AB}} {suffix}" then 1 else 0;
  ok5 = if nfc::nfc == nfc && nfd::nfd == nfd && nfkc::nfkc == nfkc && nfkd::nfkd == nfkd then 1 else 0;
  ok1 * 10000 + ok2 * 1000 + ok3 * 100 + ok4 * 10 + ok5 + nfc::chars.len + nfd::chars.len
}}
"#
    )
}

fn build_ccc_reordering_prog(rng: &mut SeedRng) -> String {
    let _rlen = rng.range_usize(1, 4);
    let pad = rng.ascii_word(_rlen);
    let reps = rng.range_usize(2, 5);
    format!(
        r#"main() -> int {{
  a = "{pad}e\u{{0302}}\u{{0323}}{pad}";
  b = "{pad}e\u{{0323}}\u{{0302}}{pad}";
  same_nfd = if a::nfd == b::nfd then 1 else 0;
  same_nfc = if a::nfc == b::nfc && a::nfc == "{pad}\u{{1EC7}}{pad}" then 1 else 0;
  loop {{
    initial i = 0;
    initial .acc = same_nfd * 100 + same_nfc * 10;
    while i < {reps};
    c = if (i mod 2) == 0 then a::nfc else b::nfd;
    acc' = acc + c::chars.len + c::codepoints.len;
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn build_hangul_roundtrip_prog(rng: &mut SeedRng) -> String {
    const SYLLABLES: &[(&str, &str)] = &[
        ("\\u{AC00}", "\\u{1100}\\u{1161}"),
        ("\\u{D55C}", "\\u{1112}\\u{1161}\\u{11AB}"),
        ("\\u{AE00}", "\\u{1100}\\u{1173}\\u{11AF}"),
        ("\\u{B300}", "\\u{1103}\\u{1162}"),
    ];
    let i1 = rng.range_usize(0, SYLLABLES.len() - 1);
    let i2 = (i1 + 1) % SYLLABLES.len();
    let (s1_nfc, s1_nfd) = SYLLABLES[i1];
    let (s2_nfc, s2_nfd) = SYLLABLES[i2];
    format!(
        r#"main() -> int {{
  comp = "{s1_nfc}{s2_nfc}";
  decomp = "{s1_nfd}{s2_nfd}";
  ok_nfd = if comp::nfd == decomp then 1 else 0;
  ok_nfc = if decomp::nfc == comp then 1 else 0;
  ok_rt = if comp::nfd::nfc == comp && decomp::nfc::nfd == decomp then 1 else 0;
  ok_nfd * 100 + ok_nfc * 10 + ok_rt + comp::chars.len * 1000 + decomp::chars.len
}}
"#
    )
}

fn build_fullwidth_nfkc_prog(rng: &mut SeedRng) -> String {
    let _rlen = rng.range_usize(2, 4);
    let tag = rng.ascii_word(_rlen);
    format!(
        r#"main() -> int {{
  fw = "\u{{FF21}}\u{{FF22}}\u{{FF23}}-{tag}-\u{{FF10}}\u{{FF11}}\u{{FF12}}";
  lig = "\u{{FB00}}\u{{FB01}}\u{{FB02}}";
  k1 = fw::nfkc;
  k2 = lig::nfkc;
  ok1 = if k1 == "ABC-{tag}-012" then 1 else 0;
  ok2 = if k2 == "fffifl" then 1 else 0;
  ok3 = if fw::nfc == fw && lig::nfc == lig then 1 else 0;
  ok4 = if k1::nfkc == k1 && k2::nfkd == k2 then 1 else 0;
  ok1 * 1000 + ok2 * 100 + ok3 * 10 + ok4 + k1::chars.len + k2::chars.len
}}
"#
    )
}

fn build_idempotence_and_facets_prog(rng: &mut SeedRng) -> String {
    let _rlen = rng.range_usize(2, 5);
    let w = rng.ascii_word(_rlen);
    let k = rng.range_i64(1, 7);
    format!(
        r#"main() -> int {{
  s = "{w}\u{{00C5}}ngstro\u{{0308}}m \u{{212B}}";
  c1 = s::nfc;
  c2 = c1::nfc;
  d1 = s::nfd;
  d2 = d1::nfd;
  k1 = s::nfkc;
  k2 = k1::nfkc;
  ok = if c1 == c2 && d1 == d2 && k1 == k2 && c1::nfd == d1 then 1 else 0;
  ok * 1000 + c1::chars.len * {k} + d1::codepoints.len
}}
"#
    )
}

fn build_ascii_zero_copy_prog(rng: &mut SeedRng) -> String {
    let _rlen = rng.range_usize(6, 14);
    let w1 = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(4, 10);
    let w2 = rng.ascii_word(_rlen);
    format!(
        r#"main() -> int {{
  s = "{w1}-{w2}_ASCII_0123456789";
  ok1 = if s::nfc == s && s::nfd == s then 1 else 0;
  ok2 = if s::nfkc == s && s::nfkd == s then 1 else 0;
  ok3 = if s::nfc::nfd::nfkc::nfkd == s then 1 else 0;
  ok1 * 100 + ok2 * 10 + ok3 + s::chars.len * 3 + s::codepoints.len
}}
"#
    )
}

fn build_ascii_chars_codepoints_prog(rng: &mut SeedRng) -> String {
    let _rlen = rng.range_usize(8, 16);
    let w = rng.ascii_word(_rlen);
    let scale = rng.range_i64(2, 9);
    format!(
        r#"main() -> int {{
  s = "{w}";
  cs = s::chars;
  cps = s::codepoints;
  same_len = if cs.len == cps.len && cs.len == s.len then 1 else 0;
  same_len * 1000 + cs.len * {scale} + cps.len
}}
"#
    )
}

fn build_ascii_loop_idempotence_prog(rng: &mut SeedRng) -> String {
    let _rlen = rng.range_usize(5, 11);
    let w = rng.ascii_word(_rlen);
    let n = rng.range_usize(4, 10);
    format!(
        r#"main() -> int {{
  base = "{w}";
  loop {{
    initial i = 0;
    initial .acc = 0;
    while i < {n};
    cur = if (i mod 2) == 0 then base::nfc else base::nfkd;
    hit = if cur == base then cur::chars.len else 0;
    acc' = acc + hit;
    i' = i + 1;
  }}.acc
}}
"#
    )
}

fn build_mixed_ascii_unicode_concat_prog(rng: &mut SeedRng) -> String {
    let _rlen = rng.range_usize(3, 7);
    let a = rng.ascii_word(_rlen);
    let _rlen = rng.range_usize(3, 7);
    let b = rng.ascii_word(_rlen);
    format!(
        r#"main() -> int {{
  ascii_part = "{a}_{b}";
  uni_part = "cafe\u{{0301}}";
  a_ok = if ascii_part::nfc == ascii_part then 1 else 0;
  u_nfc = uni_part::nfc;
  u_nfd = u_nfc::nfd;
  u_ok = if u_nfc == "caf\u{{00E9}}" && u_nfd == uni_part then 1 else 0;
  a_ok * 100 + u_ok * 10 + ascii_part::chars.len + u_nfc::chars.len + u_nfd::chars.len
}}
"#
    )
}
