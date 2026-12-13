//! Regression tests for single-field and multi-field binary grammar byte widths
//! and endianness under instance `.serializeBytes` / `.serializeBytes()` dispatch.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{OracleConfig, SyntaxMode, verify_differential_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn single_and_multi_field_binary_grammar_exact_byte_widths() -> TestRes {
    let src = r#"
struct LeU8 grammar {
  v: u8
}
struct LeU16 grammar {
  v: u16 with endian(#little)
}
struct BeU16 grammar {
  v: u16 with endian(#big)
}
struct LeU32 grammar {
  v: u32 with endian(#little)
}
struct BeU32 grammar {
  v: u32 with endian(#big)
}
struct LeU64 grammar {
  v: u64 with endian(#little)
}
struct BeU64 grammar {
  v: u64 with endian(#big)
}
struct MultiHdr grammar {
  tag: u8
  flags: u16 with endian(#little)
  len: u32 with endian(#big)
  ts: u64 with endian(#little)
}
struct Holder {
  item: LeU32,
}

ser_u8_param(x: LeU8) -> Bytes = x.serializeBytes;
ser_u32_param(x: LeU32) -> Bytes = x.serializeBytes();

roundtrip_le32(raw: Bytes) -> Bytes = match LeU32.parseBytes(raw) {
  #syntaxError(_) -> Bytes(),
  ok -> ok.serializeBytes,
};

roundtrip_be16_else(raw: Bytes) -> Bytes {
  ok = BeU16.parseBytes(raw) else #syntaxError(_) -> BeU16(v: 0);
  ok.serializeBytes
}

main() -> (int, int, int, int, int, int, int, int, bool, bool) {
  b8 = LeU8(v: 0xAB).serializeBytes;
  bl16 = LeU16(v: 0x0102).serializeBytes;
  bb16 = BeU16(v: 0x0102).serializeBytes;
  bl32 = LeU32(v: 0x01020304).serializeBytes;
  bb32 = BeU32(v: 0x01020304).serializeBytes;
  bl64 = LeU64(v: 0x0102030405060708).serializeBytes;
  bb64 = BeU64(v: 0x0102030405060708).serializeBytes;
  bm = MultiHdr(tag: 1, flags: 0x0203, len: 0x04050607, ts: 0x08090A0B0C0D0E0F).serializeBytes;

  local_u8 = LeU8(v: 0x7F);
  from_local = local_u8.serializeBytes;
  from_param_u8 = ser_u8_param(LeU8(v: 0x7F));
  from_param_u32 = ser_u32_param(LeU32(v: 0x01020304));
  from_with = (LeU32(v: 1) with { v = 0x01020304 }).serializeBytes;
  from_holder = Holder(item: LeU32(v: 0x01020304)).item.serializeBytes;
  from_match = roundtrip_le32(bl32);
  from_else = roundtrip_be16_else(bb16);

  endian_ok = (bl16[0] else #outOfBounds -> -1) == 2
    && (bl16[1] else #outOfBounds -> -1) == 1
    && (bb16[0] else #outOfBounds -> -1) == 1
    && (bb16[1] else #outOfBounds -> -1) == 2
    && (bl32[0] else #outOfBounds -> -1) == 4
    && (bl32[3] else #outOfBounds -> -1) == 1
    && (bb32[0] else #outOfBounds -> -1) == 1
    && (bb32[3] else #outOfBounds -> -1) == 4
    && (bl64[0] else #outOfBounds -> -1) == 8
    && (bb64[0] else #outOfBounds -> -1) == 1
    && (bm[0] else #outOfBounds -> -1) == 1
    && (bm[1] else #outOfBounds -> -1) == 3
    && (bm[3] else #outOfBounds -> -1) == 4
    && (bm[7] else #outOfBounds -> -1) == 15;

  routes_ok = from_local.len == 1
    && from_param_u8.len == 1
    && from_param_u32 == bl32
    && from_with == bl32
    && from_holder == bl32
    && from_match == bl32
    && from_else == bb16;

  (b8.len, bl16.len, bb16.len, bl32.len, bb32.len, bl64.len, bb64.len, bm.len, endian_ok, routes_ok)
}
"#;
    let res = verify_differential_with_mode(
        "r7_binary_grammar_widths.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )
    .map_err(|e| format!("differential check failed: {e}"))?;
    assert_eq!(
        res.kernel_canonical,
        "tuple:(int:1,int:2,int:2,int:4,int:4,int:8,int:8,int:15,bool:true,bool:true)"
    );
    Ok(())
}
