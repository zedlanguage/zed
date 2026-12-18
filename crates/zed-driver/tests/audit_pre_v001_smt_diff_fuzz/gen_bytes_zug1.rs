//! Family C (24 seeded programs: 12 binary `ZUG1` + 12 text `ZUG1`):
//! `BytesBuf` / `BytesSlice` / `SmallBytes` (`len 0..=32`, `len == 14` vs `len == 15`
//! inline-to-heap boundary) + direct `ZUG1` binary & text `struct ... grammar`
//! parse/serialize (truncated frames, bad magic, `RopeConcat` `++`, empty strings).

use super::prng::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

const LEN_BOUNDARIES: [usize; 12] = [0, 1, 7, 13, 14, 15, 16, 17, 23, 24, 31, 32];

fn make_ascii_payload(len: usize, rng: &mut SeededRng) -> String {
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789";
    let mut out = String::with_capacity(len);
    for _ in 0..len {
        let ch = *rng.pick(alphabet) as char;
        out.push(ch);
    }
    out
}

fn generate_binary_zug1_case(idx: usize, rng: &mut SeededRng) -> String {
    let len_a = LEN_BOUNDARIES[idx % LEN_BOUNDARIES.len()];
    let len_b = LEN_BOUNDARIES[(idx + 4) % LEN_BOUNDARIES.len()];
    let s_a = make_ascii_payload(len_a, rng);
    let s_b = make_ascii_payload(len_b, rng);
    let slice_lo = if len_b > 2 { idx % (len_b / 2 + 1) } else { 0 };
    let slice_hi = if len_b > slice_lo {
        len_b - (idx % 2).min(len_b - slice_lo)
    } else {
        slice_lo
    };
    let flag_b = if idx % 2 == 0 { "true" } else { "false" };

    format!(
        r#"
struct BinHdr grammar {{
  bytes(0x5A, 0x45)
  tag: u8
  flags: u8
  seq: u32 with endian(#little)
  code: u16 with endian(#big)
  val: i32 with endian(#little)
  ok: bool
}}

struct BadMagic grammar {{
  bytes(0x00, 0xFF)
  pad: u8
}}

local scan_bytes(bs: Bytes) -> int {{
  n = bs.len;
  loop i {{
    initial .acc = 0;
    while i < n;
    b0 = bs[i] else #outOfBounds -> 0;
    b1 = bs[i + 1] else #outOfBounds -> 3;
    acc' = acc + b0 + b1;
  }}.acc
}}

main() -> int {{
  ba = "{s_a}".bytes();
  bb = "{s_b}".bytes();
  sl = bb.slice({slice_lo}, {slice_hi});
  oob = ba[99] else #outOfBounds -> 19;

  raw = BinHdr(tag: {tag_v}, flags: 5, seq: {seq_v}, code: 512, val: {val_v}, ok: {flag_b}).serializeBytes;
  parsed = BinHdr.parseBytes(raw)
    else #syntaxError(_) -> BinHdr(tag: 0, flags: 0, seq: 0, code: 0, val: 0, ok: false);
  bad_raw = BadMagic(pad: 7).serializeBytes;
  bad_p = BinHdr.parseBytes(bad_raw)
    else #syntaxError(_) -> BinHdr(tag: 99, flags: 0, seq: 0, code: 0, val: 0, ok: false);

  ba.len + bb.len + sl.len + scan_bytes(ba) + scan_bytes(bb) + scan_bytes(sl)
    + oob + parsed.tag + parsed.seq + parsed.code + parsed.val + bad_p.tag
    + (if parsed.ok {{ 1 }} else {{ 0 }})
}}
"#,
        tag_v = (idx % 200) + 1,
        seq_v = 1000 + idx * 19,
        val_v = -500 + (idx as i64) * 31
    )
}

fn generate_text_zug1_case(idx: usize, rng: &mut SeededRng) -> String {
    let len_a = LEN_BOUNDARIES[idx % LEN_BOUNDARIES.len()];
    let len_b = LEN_BOUNDARIES[(idx + 5) % LEN_BOUNDARIES.len()];
    let s_a = make_ascii_payload(len_a, rng);
    let s_b = make_ascii_payload(len_b, rng);
    let word_l = make_ascii_payload(4 + (idx % 12), rng)
        .chars()
        .map(|c| if c.is_ascii_alphabetic() { c } else { 'a' })
        .collect::<String>();
    let word_r = make_ascii_payload(3 + (idx % 10), rng)
        .chars()
        .map(|c| if c.is_ascii_alphabetic() { c } else { 'z' })
        .collect::<String>();
    let num_val = 100 + (idx * 37);

    format!(
        r#"
type Word = Utf8String matching grammar {{ alpha+ }};
type Digits = Utf8String matching grammar {{ digit+ }};

struct KvRec grammar {{
  k: Word
  "="
  v: Digits
}}

local scan_bytes(bs: Bytes) -> int {{
  n = bs.len;
  loop i {{
    initial .acc = 0;
    while i < n;
    b0 = bs[i] else #outOfBounds -> 0;
    acc' = acc + b0;
  }}.acc
}}

main() -> (int, Utf8String) {{
  ba = "{s_a}".bytes();
  bb = "{s_b}".bytes();
  rope_in = "{word_l}" ++ "{word_r}" ++ "=" ++ "{num_val}";
  kv_ok = KvRec.parseText(rope_in) else #syntaxError(_) -> KvRec(k: "err", v: "0");
  kv_empty = KvRec.parseText("") else #syntaxError(_) -> KvRec(k: "empty", v: "0");
  kv_bad = KvRec.parseText("123=abc") else #syntaxError(_) -> KvRec(k: "bad", v: "9");
  tot = ba.len + bb.len + scan_bytes(ba) + scan_bytes(bb);
  (tot, kv_ok.serializeText ++ "|" ++ kv_empty.serializeText ++ "|" ++ kv_bad.serializeText)
}}
"#
    )
}

pub fn run_family_c() -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let mut rng = SeededRng::new(0xC33E_7003_5EED_0003);
    let mut summary = FamilySummary::default();
    for i in 0..12 {
        let tag = format!("fam_c_bin_zug1_{i:02}");
        let src = generate_binary_zug1_case(i, &mut rng);
        let rep = assert_4way_program(&tag, &src)?;
        if i == 0 || i == 4 || i == 5 {
            let bytes = assert_elf_and_zero_leaks(&tag, &src)?;
            summary.record(bytes);
        } else {
            summary.record(rep.aot_size_bytes);
        }
    }
    for i in 0..12 {
        let tag = format!("fam_c_txt_zug1_{i:02}");
        let src = generate_text_zug1_case(i, &mut rng);
        let rep = assert_4way_program(&tag, &src)?;
        if i == 0 || i == 11 {
            let bytes = assert_elf_and_zero_leaks(&tag, &src)?;
            summary.record(bytes);
        } else {
            summary.record(rep.aot_size_bytes);
        }
    }
    Ok(summary)
}
