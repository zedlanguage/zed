//! Pure-Zed x86-64 backend EVEX opmask predication (`aaa`, `{z}`) decoupled from the `LL`
//! lane width: `decode(encode(i)) == i`, single-bit-flip detection, an independent Rust byte
//! oracle, an `llvm-mc` oracle, Skylake-X vs `v4+` gating, and 4-way differential parity.

use std::io::Write as _;
use std::process::{Command, Stdio};

use super::{TestRes, four_way, repo};

type EvexSample = (&'static str, u8, u8, u8, u8, u8, u8, u8);

/// `(op, dst, src, src2, ll, aaa, z, imm)` EVEX samples mirroring `samples.zed::evex_pred_samples`.
const EVEX_SAMPLES: [EvexSample; 9] = [
    ("vpermb", 3, 4, 11, 0, 1, 0, 0),
    ("vpermb", 12, 5, 6, 1, 7, 1, 0),
    ("vpermb", 0, 15, 8, 2, 0, 0, 0),
    ("vpermb", 9, 1, 2, 2, 3, 1, 0),
    ("vgf2p8affineqb", 1, 2, 9, 0, 2, 1, 27),
    ("vgf2p8affineqb", 14, 13, 10, 1, 5, 0, 255),
    ("vgf2p8affineqb", 7, 8, 15, 2, 6, 1, 0),
    ("vpdpbusd", 5, 6, 12, 2, 4, 0, 0),
    ("vpdpbusd", 13, 0, 3, 2, 1, 1, 0),
];

/// Independent Rust EVEX encoder oracle (Intel SDM Vol. 2 §2.7 field layout).
fn evex_oracle(s: EvexSample) -> Vec<u8> {
    let (op, dst, src, src2, ll, aaa, z, imm) = s;
    let (mmm, w, opc) = match op {
        "vgf2p8affineqb" => (3, 1, 0xce),
        "vpermb" => (2, 0, 0x8d),
        _ => (2, 0, 0x50),
    };
    let p0 = ((1 - (dst >> 3)) << 7) | 0x40 | ((1 - (src2 >> 3)) << 5) | 0x10 | mmm;
    let p1 = (w << 7) | ((15 - src) << 3) | 0x04 | 0x01;
    let p2 = (z << 7) | (ll << 5) | 0x08 | aaa;
    let mut out = vec![0x62, p0, p1, p2, opc, 0xc0 | ((dst & 7) << 3) | (src2 & 7)];
    if op == "vgf2p8affineqb" {
        out.push(imm);
    }
    out
}

fn evex_asm(s: EvexSample) -> String {
    let (op, dst, src, src2, ll, aaa, z, imm) = s;
    let r = ["xmm", "ymm", "zmm"][usize::from(ll)];
    let k = if aaa == 0 {
        String::new()
    } else {
        format!(" {{k{aaa}}}")
    };
    let zz = if z == 1 { " {z}" } else { "" };
    let tail = if op == "vgf2p8affineqb" {
        format!(", {imm}")
    } else {
        String::new()
    };
    format!("{op}\t{r}{dst}{k}{zz}, {r}{src}, {r}{src2}{tail}")
}

/// Skylake-X vs `v4+` EVEX gating bits (MSB first), matching `X64_EVEX_DRIVER::skx_gate`.
const SKX_GATE_BITS: [bool; 12] = [
    true, true, true, false, false, true, true, true, false, true, false, false,
];

const X64_EVEX_DRIVER: &str = r#"
import bytes_util.{gi, si};
import decode.{decode_inst};
import encode.{encode_inst};
import inst.{OP_NOP, OP_VGF2P8AFFINEQB, OP_VPDPBUSD_ZMM, OP_VPERMB, inst_evex, inst_zero, x64_inst_eq};
import isa_tiers.{
  FEAT_GFNI, TIER_V3_PLUS_MASK, TIER_V4_PLUS_MASK, TIER_V4_SKYLAKE_MASK, isa_allows_evex_inst,
  isa_evex_req_features, isa_has_features,
};
import samples.{
  encode_evex_pred_samples, evex_noncanonical_rejections, evex_pred_samples, verify_evex_pred_roundtrip,
};

b2i(b: bool) -> int = if b then 1 else 0;

skx_gate() -> int {
  skx = TIER_V4_SKYLAKE_MASK;
  v4p = TIER_V4_PLUS_MASK;
  gf = bitOr(skx, FEAT_GFNI);
  bits = [
    isa_has_features(skx, isa_evex_req_features(0, true)),
    isa_has_features(skx, isa_evex_req_features(1, true)),
    isa_has_features(skx, isa_evex_req_features(1, false)),
    isa_has_features(skx, isa_evex_req_features(2, false)),
    isa_has_features(skx, isa_evex_req_features(2, true)),
    isa_has_features(v4p, isa_evex_req_features(2, true)),
    isa_evex_req_features(3, false) < 0 && isa_evex_req_features(0, true) == isa_evex_req_features(0, false),
    isa_allows_evex_inst(gf, inst_evex(OP_VGF2P8AFFINEQB, 1, 2, 9, 1, 3, 1, 0)),
    isa_allows_evex_inst(gf, inst_evex(OP_VGF2P8AFFINEQB, 1, 2, 9, 2, 3, 1, 0)),
    isa_allows_evex_inst(v4p, inst_evex(OP_VPDPBUSD_ZMM, 5, 6, 12, 0, 4, 1, 0)),
    isa_allows_evex_inst(skx, inst_evex(OP_VPERMB, 3, 4, 11, 0, 1, 0, 0)),
    isa_allows_evex_inst(TIER_V3_PLUS_MASK, inst_evex(OP_VPERMB, 3, 4, 11, 0, 0, 0, 0)),
  ];
  loop i {
    initial .acc = 0;
    while i < bits.len;
    acc' = acc * 2 + b2i(bits[i] else #outOfBounds -> false);
  }.acc
}

flips_all_caught() -> int {
  samples = evex_pred_samples();
  empty = inst_zero(OP_NOP);
  res = loop i {
    initial .flips = 0;
    initial .caught = 0;
    while i < samples.len;
    inst = samples[i] else #outOfBounds -> empty;
    enc = encode_inst(inst) else #invalidInst -> [];
    sub = loop k {
      initial .f = 0;
      initial .c = 0;
      while k < enc.len * 8;
      flipped = si(enc, shr(k, 3), bitXor(gi(enc, shr(k, 3), 0), shl(1, bitAnd(k, 7))));
      hit = match decode_inst(flipped, 0) {
        #decodeError -> true,
        dec -> dec.next_off != flipped.len || !x64_inst_eq(dec.inst, inst),
      };
      f' = f + 1;
      c' = c + b2i(hit);
    };
    flips' = flips + sub.f;
    caught' = caught + sub.c;
  };
  b2i(res.flips > 400 && res.flips == res.caught)
}

bytes_match() -> int {
  got = encode_evex_pred_samples();
  want = EXPECTED_BYTES;
  same = loop i {
    initial .ok = got.len == want.len;
    while i < want.len && ok;
    ok' = gi(got, i, -1) == gi(want, i, -2);
  }.ok;
  b2i(same)
}

main() -> int = verify_evex_pred_roundtrip() * 100000000
  + evex_noncanonical_rejections() * 1000000
  + bytes_match() * 100000
  + flips_all_caught() * 10000
  + skx_gate();
"#;

#[test]
fn lemire_x64_full_evex_predication_decoupled_from_zmm_width_four_way() -> TestRes {
    let bytes: Vec<u8> = EVEX_SAMPLES.iter().flat_map(|&s| evex_oracle(s)).collect();
    let lit: Vec<String> = bytes.iter().map(u8::to_string).collect();
    let driver = X64_EVEX_DRIVER.replace("EXPECTED_BYTES", &format!("[{}]", lit.join(", ")));
    let gate = SKX_GATE_BITS
        .iter()
        .fold(0_i64, |acc, &b| acc * 2 + i64::from(b));
    let want = 9 * 100_000_000 + 8 * 1_000_000 + 100_000 + 10_000 + gate;
    let dirs = [(repo().join("zed/backend/x64_full"), "")];
    assert_eq!(
        four_way("x64_evex_pred", &dirs, &driver)?,
        format!("int:{want}")
    );
    // Negative control: the old hardcoded `z = 0, aaa = 0` encoder could not produce these bytes.
    let pred = |s: EvexSample| evex_oracle(s)[3] & 0x87 != 0;
    assert_eq!(EVEX_SAMPLES.iter().filter(|&&s| pred(s)).count(), 8);

    let hex: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    let mut child = Command::new("/usr/bin/llvm-mc")
        .args([
            "--disassemble",
            "--triple=x86_64-unknown-linux-gnu",
            "--mcpu=icelake-server",
        ])
        .arg("--output-asm-variant=1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or("no llvm-mc stdin")?
        .write_all(hex.join(" ").as_bytes())?;
    let out = child.wait_with_output()?;
    assert!(
        out.status.success() && out.stderr.is_empty(),
        "llvm-mc: {out:?}"
    );
    let asm = String::from_utf8(out.stdout)?;
    for s in EVEX_SAMPLES {
        let needle = evex_asm(s);
        assert!(asm.contains(&needle), "llvm-mc missing `{needle}`:\n{asm}");
    }
    Ok(())
}
