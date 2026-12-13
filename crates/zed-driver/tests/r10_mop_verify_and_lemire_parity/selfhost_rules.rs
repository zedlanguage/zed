//! Rust-vs-pure-Zed selfhost differential parity (4-way `< 1 MB` stripped ELF) for the new
//! Step 9C abstract-domain bitwise/congruence rules (`zed/selfhost/domains/interval_bits.zed`,
//! `product_ops.zed`) and verified `i64` bitvector peephole rules (`zed/selfhost/opt/bv_peephole.zed`),
//! plus structural verification of `verify/lean/ZedVerify.lean` theorem & ablation markers.

use std::fs;

use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_num::Int;
use zed_opt::bv_peephole::{
    BV_PEEPHOLE_LEAN_THEOREMS, BvDivKind, BvOperands, BvPeepholeRule, select_div_const,
    select_mul_const, select_rem_const,
};

use super::lemire::{TestRes, repo};
use super::mop_verify::four_way_audited;

fn encode_interval(iv: &Interval) -> String {
    match iv {
        Interval::Empty => "E".to_owned(),
        Interval::Range { lo, hi } => format!("[{},{}]", encode_bound(lo), encode_bound(hi)),
    }
}

fn encode_bound(b: &Bound) -> String {
    match b {
        Bound::NegInf => "-inf".to_owned(),
        Bound::PosInf => "+inf".to_owned(),
        Bound::Finite(v) => v.to_string(),
    }
}

fn encode_cong(c: &Congruence) -> String {
    format!("({},{})", c.modulus, c.residue)
}

fn rust_domains_digest() -> Result<String, Box<dyn std::error::Error>> {
    let pairs = [
        (Interval::from_i64(0, 5), Interval::from_i64(-100, 100)),
        (Interval::from_i64(-8, -1), Interval::from_i64(-3, -2)),
        (Interval::from_i64(-3, 4), Interval::from_i64(-5, 6)),
        (Interval::from_i64(1, 5), Interval::from_i64(2, 9)),
        (Interval::from_i64(-9, -4), Interval::from_i64(-6, -2)),
        (Interval::top(), Interval::from_i64(0, 9)),
        (
            Interval::at_least(Int::zero()),
            Interval::at_most(Int::from(-1)),
        ),
    ];
    let mut parts = Vec::new();
    for (a, b) in &pairs {
        parts.push(format!(
            "{}|{}|{}|{}|{}|{}",
            encode_interval(&a.bit_not()),
            encode_interval(&a.shl(3)),
            encode_interval(&a.shr(2)),
            encode_interval(&a.bit_and(b)),
            encode_interval(&a.bit_or(b)),
            encode_interval(&a.bit_xor(b)),
        ));
    }
    let c_x = Congruence::new(Int::from(6), Int::from(1));
    let c_d = Congruence::new(Int::from(4), Int::from(2));
    let xd = IntDomain::reduce(Interval::top(), c_x, None).ok_or("xd")?;
    let dd = IntDomain::reduce(Interval::top(), c_d, None).ok_or("dd")?;
    let rem_c = xd.rem_euclid(&dd).ok_or("rem")?;
    let div_3 = xd
        .div_euclid(&IntDomain::singleton(Int::from(3)))
        .ok_or("d3")?;
    let div_n3 = xd
        .div_euclid(&IntDomain::singleton(Int::from(-3)))
        .ok_or("dn3")?;
    let div_4 = xd
        .div_euclid(&IntDomain::singleton(Int::from(4)))
        .ok_or("d4")?;
    parts.push(format!(
        "{}|{}|{}|{}",
        encode_cong(rem_c.congruence()),
        encode_cong(div_3.congruence()),
        encode_cong(div_n3.congruence()),
        encode_cong(div_4.congruence()),
    ));
    Ok(parts.join(";"))
}

fn rust_peephole_digest() -> String {
    let rules = [
        BvPeepholeRule::MulLea { shift: 1 },
        BvPeepholeRule::MulLea { shift: 2 },
        BvPeepholeRule::MulLea { shift: 3 },
        BvPeepholeRule::MulPow2Shl { k: 5 },
        BvPeepholeRule::UDivPow2Shr { k: 3 },
        BvPeepholeRule::URemPow2Mask { k: 3 },
        BvPeepholeRule::DivEuclidPow2Sar { k: 2 },
        BvPeepholeRule::RemEuclidPow2Mask { k: 2 },
        BvPeepholeRule::SDivPow2NonNeg { k: 2 },
        BvPeepholeRule::SDivNegOne,
        BvPeepholeRule::CtSelectMask,
        BvPeepholeRule::AbsBranchless,
    ];
    let xs = [i64::MIN, -17, -1, 0, 1, 19, i64::MAX];
    let mut parts = Vec::new();
    for rule in rules {
        let mut row = vec![rule.lean_theorem().to_owned()];
        for &x in &xs {
            let ops = BvOperands {
                x,
                y: 42,
                cond: x < 0,
            };
            let lhs = rule
                .lhs_eval(ops)
                .map_or_else(|| "T".to_owned(), |v| v.to_string());
            let rhs = rule
                .rhs_eval(ops)
                .map_or_else(|| "I".to_owned(), |v| v.to_string());
            row.push(format!("{}:{lhs}={rhs}", u8::from(rule.admits(ops))));
        }
        parts.push(row.join(","));
    }
    let sels = [
        select_mul_const(3).is_some(),
        select_mul_const(5).is_some(),
        select_mul_const(9).is_some(),
        select_mul_const(6).is_some(),
        select_div_const(BvDivKind::Unsigned, 16, false).is_some(),
        select_div_const(BvDivKind::Euclid, 4, false).is_some(),
        select_div_const(BvDivKind::SignedTrunc, 4, true).is_some(),
        select_div_const(BvDivKind::SignedTrunc, 4, false).is_some(),
        select_div_const(BvDivKind::SignedTrunc, -1, false).is_some(),
        select_rem_const(BvDivKind::Euclid, 8).is_some(),
        select_rem_const(BvDivKind::SignedTrunc, 8).is_some(),
    ];
    let sel_str: String = sels.iter().map(|&b| if b { '1' } else { '0' }).collect();
    format!("{}|{}", parts.join(";"), sel_str)
}

const DOMAINS_AND_OPT_SELFHOST_DRIVER: &str = r#"//! 4-way differential parity probe for `domains.interval_bits`, `domains.product_ops`, and `opt.bv_peephole`.
import domains.bound.{Bound};
import domains.congruence.{Congruence, cong_new, cong_singleton};
import domains.interval.{Interval, iv_at_least, iv_at_most, iv_from_i64, iv_top};
import domains.interval_bits.{iv_bit_and, iv_bit_not, iv_bit_or, iv_bit_xor, iv_shl, iv_shr};
import domains.product_ops.{div_euclid_congruence, rem_euclid_congruence};
import num.error.{int_dec_str};
import opt.bv_peephole.{
  BvRule,
  bvp_admits,
  bvp_lean_theorem,
  bvp_lhs_eval,
  bvp_rhs_eval,
  bvp_select_div_const,
  bvp_select_mul_const,
  bvp_select_rem_const,
};

local enc_b(b: Bound) -> Utf8String = match b {
  #negInf -> "-inf",
  #posInf -> "+inf",
  #finite(v) -> int_dec_str(v),
};

local enc_iv(iv: Interval) -> Utf8String = match iv {
  #empty -> "E",
  #range(lo, hi) -> "[" ++ enc_b(lo) ++ "," ++ enc_b(hi) ++ "]",
};

local enc_c(c: Congruence) -> Utf8String = "(" ++ int_dec_str(c.modulus) ++ "," ++ int_dec_str(c.residue) ++ ")";

local dom_row(a: Interval, b: Interval) -> Utf8String = enc_iv(iv_bit_not(a))
  ++ "|"
  ++ enc_iv(iv_shl(a, 3))
  ++ "|"
  ++ enc_iv(iv_shr(a, 2))
  ++ "|"
  ++ enc_iv(iv_bit_and(a, b))
  ++ "|"
  ++ enc_iv(iv_bit_or(a, b))
  ++ "|"
  ++ enc_iv(iv_bit_xor(a, b));

local dom_digest() -> Utf8String {
  as_ = [
    iv_from_i64(0, 5),
    iv_from_i64(-8, -1),
    iv_from_i64(-3, 4),
    iv_from_i64(1, 5),
    iv_from_i64(-9, -4),
    iv_top(),
    iv_at_least(0),
  ];
  bs = [
    iv_from_i64(-100, 100),
    iv_from_i64(-3, -2),
    iv_from_i64(-5, 6),
    iv_from_i64(2, 9),
    iv_from_i64(-6, -2),
    iv_from_i64(0, 9),
    iv_at_most(-1),
  ];
  rows = loop i {
    initial .out = "";
    while i < as_.len;
    a = as_[i] else #outOfBounds -> #empty;
    b = bs[i] else #outOfBounds -> #empty;
    out' = out ++ (if i > 0 then ";" else "") ++ dom_row(a, b);
  }.out;
  cx = cong_new(6, 1);
  cd = cong_new(4, 2);
  cs = enc_c(rem_euclid_congruence(cx, cd))
    ++ "|"
    ++ enc_c(div_euclid_congruence(cx, cong_singleton(3)))
    ++ "|"
    ++ enc_c(div_euclid_congruence(cx, cong_singleton(-3)))
    ++ "|"
    ++ enc_c(div_euclid_congruence(cx, cong_singleton(4)));
  rows ++ ";" ++ cs
}

local is_some_rule(r: BvRule | #none) -> Utf8String = match r { #none -> "0", _ -> "1" };

local rule_row(r: BvRule, xs: [int]) -> Utf8String = loop i {
  initial .out = bvp_lean_theorem(r);
  while i < xs.len;
  x = xs[i] else #outOfBounds -> 0;
  a = if bvp_admits(r, x) then "1" else "0";
  lhs = match bvp_lhs_eval(r, x, 42, x < 0) { #trap -> "T", v -> int_dec_str(v) };
  rhs = match bvp_rhs_eval(r, x, 42, x < 0) { #illFormed -> "I", v -> int_dec_str(v) };
  out' = out ++ "," ++ a ++ ":" ++ lhs ++ "=" ++ rhs;
}.out;

local peep_digest() -> Utf8String {
  rules = [
    #mulLea(shift: 1),
    #mulLea(shift: 2),
    #mulLea(shift: 3),
    #mulPow2Shl(k: 5),
    #uDivPow2Shr(k: 3),
    #uRemPow2Mask(k: 3),
    #divEuclidPow2Sar(k: 2),
    #remEuclidPow2Mask(k: 2),
    #sDivPow2NonNeg(k: 2),
    #sDivNegOne,
    #ctSelectMask,
    #absBranchless,
  ];
  xs = [-shl(1, 63), -17, -1, 0, 1, 19, shl(1, 63) - 1];
  rows = loop i {
    initial .out = "";
    while i < rules.len;
    r = rules[i] else #outOfBounds -> #sDivNegOne;
    out' = out ++ (if i > 0 then ";" else "") ++ rule_row(r, xs);
  }.out;
  sel = is_some_rule(bvp_select_mul_const(3))
    ++ is_some_rule(bvp_select_mul_const(5))
    ++ is_some_rule(bvp_select_mul_const(9))
    ++ is_some_rule(bvp_select_mul_const(6))
    ++ is_some_rule(bvp_select_div_const(#unsigned, 16, false))
    ++ is_some_rule(bvp_select_div_const(#euclid, 4, false))
    ++ is_some_rule(bvp_select_div_const(#signedTrunc, 4, true))
    ++ is_some_rule(bvp_select_div_const(#signedTrunc, 4, false))
    ++ is_some_rule(bvp_select_div_const(#signedTrunc, -1, false))
    ++ is_some_rule(bvp_select_rem_const(#euclid, 8))
    ++ is_some_rule(bvp_select_rem_const(#signedTrunc, 8));
  rows ++ "|" ++ sel
}

main() -> Utf8String = dom_digest() ++ "||" ++ peep_digest();
"#;

#[test]
fn domains_interval_bits_congruence_and_opt_bv_peephole_rust_vs_selfhost_four_way() -> TestRes {
    let want = format!("{}||{}", rust_domains_digest()?, rust_peephole_digest());
    let dirs = [
        (repo().join("zed/selfhost/domains"), "domains"),
        (repo().join("zed/selfhost/num"), "num"),
        (repo().join("zed/selfhost/opt"), "opt"),
    ];
    let got_canon = four_way_audited("selfhost_dom_peep", &dirs, DOMAINS_AND_OPT_SELFHOST_DRIVER)?;
    let got = got_canon
        .strip_prefix("str:\"")
        .and_then(|s| s.strip_suffix('"'))
        .ok_or_else(|| format!("unexpected canonical string: {got_canon}"))?;
    assert_eq!(got, want, "Rust vs pure-Zed selfhost domain/peephole drift");
    Ok(())
}

/// Strips `-- ...` line comments and `/- ... -/` nested block comments from Lean source.
fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut depth = 0usize;
    while i < bytes.len() {
        if depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else if depth == 0 {
            out.push(bytes[i] as char);
            i += 1;
        } else {
            i += 1;
        }
    }
    out
}

const REQUIRED_LEAN_THEOREMS: &[&str] = &[
    "cong_divisor_step_dvd",
    "cong_rem_euclid_sound",
    "cong_div_euclid_sound",
    "ival_bit_not_sound",
    "ival_shl_sound",
    "ival_shr_sound",
    "ival_and_nonneg_sound",
    "ival_or_nonneg_sound",
    "ival_xor_nonneg_sound",
    "mop_checker_sound",
    "isa_lowering_sound",
    "isa_decode_footprint",
    "x86Lowering_wf",
    "a64Lowering_wf",
    "x86Demo_safe",
    "rel_total_refine_of_meets_partial",
    "relsim_partial_equiv",
    "relsim_pointwise",
    "mop_mul3_lea",
    "mop_mul_pow2_shl",
    "mop_udiv_pow2_shr",
    "mop_mul3_lea_total_refine",
    "ct_trace_equiv",
    "ctSelect_trace_equiv",
];

const FORBIDDEN_LEAN_TOKENS: &[&str] = &[
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "partial",
    "opaque",
    "native_decide",
    "bv_decide",
    "sorryAx",
    "ofReduceBool",
    "trustCompiler",
];

#[test]
fn lean_mop_verify_theorems_axiom_free_and_ablation_markers_intact() -> TestRes {
    let src = fs::read_to_string(repo().join("verify/lean/ZedVerify.lean"))?;
    for thm in REQUIRED_LEAN_THEOREMS
        .iter()
        .chain(BV_PEEPHOLE_LEAN_THEOREMS.iter())
    {
        assert!(
            src.contains(&format!("theorem {thm} ")) || src.contains(&format!("theorem {thm}\n")),
            "ZedVerify.lean missing `theorem {thm}`"
        );
        assert!(
            src.contains(&format!("#print axioms {thm}")),
            "ZedVerify.lean missing `#print axioms {thm}` guard"
        );
    }
    for ablation in [
        "ablation:div-dvd",
        "ablation:sdiv-nonneg",
        "ablation:free",
        "ablation:bounds",
        "ablation:liveness",
        "ablation:doit",
        "ablation:ct-branch",
    ] {
        assert!(
            src.contains(&format!("-- {ablation}")),
            "ZedVerify.lean missing `{ablation}` marker"
        );
    }
    let code = strip_lean_comments(&src);
    let tokens: Vec<&str> = code
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|s| !s.is_empty())
        .collect();
    for forbidden in FORBIDDEN_LEAN_TOKENS {
        assert!(
            !tokens.contains(forbidden),
            "ZedVerify.lean code contains forbidden token `{forbidden}`"
        );
    }
    Ok(())
}
