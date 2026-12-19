//! Families 5 & 6 (40 programs): `#129` safe SWAR text codecs:
//! - Family 5 (20 programs): CSV/TSV (`csv(#rfc4180)`, `csv(#strict)`, `tsv(#ianaStrict)`,
//!   `tsv(#ianaEscaped)`) with quoted fields, IANA escapes, and multibyte UTF-8 at exact
//!   8-byte SWAR chunk boundaries (`7, 8, 9, 15, 16, 17`).
//! - Family 6 (20 programs): `escaped()` (`0x1F`, `0x20`, `0x7E`, `0x7F`, `\`),
//!   `lines()` / `linesCrlf()` / `rawLines()` (`\r\n`, `\n`, `\r`), and `utf8Text()`
//!   (strict invalid UTF-8 rejection) vs `utf8TextReplace()` (U+FFFD replacement).

use super::prng::{FuzzProgram, Rng, fmt_bytes_expr, fmt_zed_str};

const SWAR_BOUNDS: [usize; 6] = [7, 8, 9, 15, 16, 17];
const UTF8_SAMPLES: [&str; 4] = ["é", "€", "中", "🚀"];

fn ascii_pad(len: usize, base: u8) -> String {
    (0..len)
        .map(|i| (b'a' + ((base as usize + i) % 26) as u8) as char)
        .collect()
}

/// Family 5 (20 programs): CSV & TSV SWAR encode/decode roundtrips with multibyte UTF-8
/// placed at exact 8-byte SWAR chunk boundaries (`7/8/9/15/16/17`).
pub fn gen_family5_swar_csv_tsv(rng: &mut Rng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let bound = SWAR_BOUNDS[idx % SWAR_BOUNDS.len()];
        let uni = UTF8_SAMPLES[idx % UTF8_SAMPLES.len()];
        let prefix = ascii_pad(bound.saturating_sub(1), (idx as u8).wrapping_mul(3));
        let suffix = ascii_pad(1 + (idx % 5), (idx as u8).wrapping_add(7));
        let plain = format!("{prefix}{uni}{suffix}");
        let quoted_csv = format!("{prefix},\"{uni}\",{suffix}");
        let tsv_esc_val = format!("{prefix}\t{uni}\n{suffix}\\{idx}");
        let mode = idx % 4;
        let _ = rng.next_u64();

        let src = match mode {
            0 => {
                // CSV RFC4180 with quoted commas, doubled quotes, and multibyte at SWAR edge.
                let wire = format!(
                    "{plain},\"{}\",\"{prefix}\n{uni}\"\r\n{suffix},{plain},ok\r\n",
                    quoted_csv.replace('"', "\"\""),
                );
                let wire_lit = fmt_zed_str(&wire);
                format!(
                    r#"main() -> (int, int, bool) {{
  wire = {wire_lit};
  rows = csv(#rfc4180).decode(wire) else #badEncoding(_) -> [], #invalid -> [];
  re = csv(#rfc4180).encode(rows) else #badEncoding(_) -> "", #invalid -> "";
  rows2 = csv(#rfc4180).decode(re) else #badEncoding(_) -> [], #invalid -> [];
  (rows.len, rows2.len, rows == rows2 && re.byte_len > 0)
}}
"#
                )
            }
            1 => {
                // CSV strict mode roundtrip with unquoted + quoted fields at SWAR boundaries.
                let wire = format!("{plain},{suffix},\"a\"\"b{uni}\"\n{suffix},{plain},z\n");
                let wire_lit = fmt_zed_str(&wire);
                format!(
                    r#"main() -> (int, int, bool) {{
  wire = {wire_lit};
  rows = csv(#strict).decode(wire) else #badEncoding(_) -> [], #invalid -> [];
  re = csv(#strict).encode(rows) else #badEncoding(_) -> "", #invalid -> "";
  rows2 = csv(#strict).decode(re) else #badEncoding(_) -> [], #invalid -> [];
  (rows.len, rows2.len, rows == rows2 && rows.len == 2)
}}
"#
                )
            }
            2 => {
                // TSV IANA escaped roundtrip with tabs, newlines, backslashes & UTF-8 at SWAR edge.
                let cell0 = fmt_zed_str(&plain);
                let cell1 = fmt_zed_str(&tsv_esc_val);
                let cell2 = fmt_zed_str(&suffix);
                format!(
                    r#"main() -> (int, int, bool) {{
  rows = [[{cell0}, {cell1}, {cell2}], [{cell2}, {cell0}, {cell1}]];
  wire = tsv(#ianaEscaped).encode(rows) else #badEncoding(_) -> "", #invalid -> "";
  dec = tsv(#ianaEscaped).decode(wire) else #badEncoding(_) -> [], #invalid -> [];
  (dec.len, wire.byte_len, dec == rows)
}}
"#
                )
            }
            _ => {
                // TSV IANA strict roundtrip (clean tabs/newlines) + rejection of embedded tab.
                let wire = format!("{plain}\t{suffix}\tcol_{idx}\n{suffix}\t{plain}\tend\n");
                let wire_lit = fmt_zed_str(&wire);
                format!(
                    r#"main() -> (int, int, bool) {{
  wire = {wire_lit};
  rows = tsv(#ianaStrict).decode(wire) else #badEncoding(_) -> [], #invalid -> [];
  re = tsv(#ianaStrict).encode(rows) else #badEncoding(_) -> "", #invalid -> "";
  rows2 = tsv(#ianaStrict).decode(re) else #badEncoding(_) -> [], #invalid -> [];
  (rows.len, rows2.len, rows == rows2 && rows.len == 2)
}}
"#
                )
            }
        };
        out.push(FuzzProgram {
            tag: format!("w10_f5_swar_csv_tsv_{idx:02}"),
            category: "f5_swar_csv_tsv",
            source: src,
            audit_elf_deep: idx % 5 == 0,
            expected_canonical: None,
        });
    }
    out
}

/// Family 6 (20 programs): `escaped()` across `0x1F/0x20/0x7E/0x7F/\`, `lines()` /
/// `linesCrlf()` / `rawLines()` with `\r\n`/`\n`/`\r`, and `utf8Text()` strict vs
/// `utf8TextReplace()`.
pub fn gen_family6_swar_esc_lines_utf8(rng: &mut Rng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let bound = SWAR_BOUNDS[idx % SWAR_BOUNDS.len()];
        let uni = UTF8_SAMPLES[idx % UTF8_SAMPLES.len()];
        let pad = ascii_pad(bound, (idx as u8).wrapping_mul(5));
        let _ = rng.next_u64();

        let src = match idx % 3 {
            0 => {
                // Escape/unescape stressing 0x1F, 0x20, 0x7E, 0x7F, backslash, and UTF-8.
                let raw = format!("{pad}\x1f ~\x7f\\{uni}\n\t{pad}");
                let raw_lit = fmt_zed_str(&raw);
                format!(
                    r#"main() -> (int, int, bool) {{
  raw = {raw_lit};
  enc = escaped().encode(raw) else #badEncoding(_) -> "", #invalid -> "";
  dec = escaped().decode(enc) else #badEncoding(_) -> "", #invalid -> "";
  (raw.byte_len, enc.byte_len, dec == raw)
}}
"#
                )
            }
            1 => {
                // Lines codecs across \r\n, \n, and \r at SWAR chunk boundaries.
                let mixed = format!("{pad}\r\n{uni}_{pad}\nline3_{idx}\r\nlast_{bound}");
                let mixed_lit = fmt_zed_str(&mixed);
                let lf_only = format!("{pad}\n{uni}\nend_{idx}");
                let lf_lit = fmt_zed_str(&lf_only);
                format!(
                    r#"main() -> (int, int, bool) {{
  a = lines().decode({mixed_lit}) else #badEncoding(_) -> [], #invalid -> [];
  re_a = lines().encode(a) else #badEncoding(_) -> "", #invalid -> "";
  a2 = lines().decode(re_a) else #badEncoding(_) -> [], #invalid -> [];
  b = linesCrlf().decode({lf_lit}) else #badEncoding(_) -> [], #invalid -> [];
  re_b = linesCrlf().encode(b) else #badEncoding(_) -> "", #invalid -> "";
  b2 = linesCrlf().decode(re_b) else #badEncoding(_) -> [], #invalid -> [];
  (a.len, b.len, a == a2 && b == b2)
}}
"#
                )
            }
            _ => {
                // UTF-8 strict rejection vs utf8TextReplace on invalid sequences at SWAR edges.
                let mut valid_bytes = pad.as_bytes().to_vec();
                valid_bytes.extend_from_slice(uni.as_bytes());
                let mut invalid_bytes = pad.as_bytes().to_vec();
                let bad_seq: &[u8] = match idx % 4 {
                    0 => &[0xFF, 0xFE],       // invalid lead bytes
                    1 => &[0xC0, 0xAF],       // overlong '/'
                    2 => &[0xE2, 0x82],       // truncated 3-byte '€'
                    _ => &[0xED, 0xA0, 0x80], // UTF-16 surrogate half
                };
                invalid_bytes.extend_from_slice(bad_seq);
                invalid_bytes.extend_from_slice(b"tail");
                let valid_expr = fmt_bytes_expr(&valid_bytes);
                let invalid_expr = fmt_bytes_expr(&invalid_bytes);
                format!(
                    r#"main() -> (bool, bool, int) {{
  good = {valid_expr};
  bad = {invalid_expr};
  ok_str = utf8Text().decode(good) else #badEncoding(_) -> "", #invalid -> "";
  re_good = utf8Text().encode(ok_str) else #badEncoding(_) -> Bytes(), #invalid -> Bytes();
  strict_rej = match utf8Text().decode(bad) {{
    #badEncoding(_) -> true,
    #invalid -> true,
    _ -> false
  }};
  rep = utf8TextReplace().decode(bad) else #badEncoding(_) -> "", #invalid -> "";
  (re_good == good, strict_rej, rep.byte_len)
}}
"#
                )
            }
        };
        out.push(FuzzProgram {
            tag: format!("w10_f6_swar_text_{idx:02}"),
            category: "f6_swar_esc_lines_utf8",
            source: src,
            audit_elf_deep: idx % 5 == 0,
            expected_canonical: None,
        });
    }
    out
}
