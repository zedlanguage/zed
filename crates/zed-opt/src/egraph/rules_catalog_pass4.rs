//! Pass 4 Z3/Lean-verified weakly term-acyclic integer, min/max absorption,
//! bitwise complement/absorption/cancellation, and two's-complement bridge
//! rewrite rules (`ids 31..=47`).

#![forbid(unsafe_code)]

use zed_num::Int;

use super::analysis::RewriteSafety;
use super::node::{EAcOp, EBinOp, EUnaryOp};
use super::pat::EPatBuilder;
use super::rules::{EGraphRewriteRule, ProofLawFlag, RuleGuard};

/// Appends the 17 Pass 4 Z3/Lean-verified rules (`ids 31..=47`) onto `out`.
pub(super) fn push_pass4_rules(out: &mut Vec<EGraphRewriteRule>) {
    push_pass4_int_rules(out);
    push_pass4_bitwise_rules(out);
    push_pass4_twos_complement_rules(out);
    out.sort_by_key(|r| r.id);
}

fn push_pass4_int_rules(out: &mut Vec<EGraphRewriteRule>) {
    let fi = Some(ProofLawFlag::ExactInteger);
    let nf = RuleGuard::NonFloatClass;
    // 31: add(x, neg(x)) -> 0
    out.push(make_ac_unary_self_const(
        31,
        "add_neg_self",
        EAcOp::Add,
        EUnaryOp::Neg,
        0,
        fi,
    ));
    // 32: sub(0, x) -> neg(x)
    out.push(make_sub_zero_lhs_neg(nf, fi));
    // 33: sub(x, neg(y)) -> add(x, y)
    out.push(make_sub_neg_rhs_add(nf, fi));
    // 34: abs(neg(x)) -> abs(x)
    out.push(make_abs_neg(nf, fi));
    // 35: mul(x, -1) -> neg(x)
    out.push(make_ac_const_to_unary(
        35,
        "mul_neg_one",
        EAcOp::Mul,
        -1,
        EUnaryOp::Neg,
        fi,
    ));
    // 36: min(x, max(x, y)) -> x
    out.push(make_ac_absorb(
        36,
        "min_absorb_max",
        EAcOp::Min,
        EAcOp::Max,
        fi,
    ));
    // 37: max(x, min(x, y)) -> x
    out.push(make_ac_absorb(
        37,
        "max_absorb_min",
        EAcOp::Max,
        EAcOp::Min,
        fi,
    ));
}

fn push_pass4_bitwise_rules(out: &mut Vec<EGraphRewriteRule>) {
    let fb = Some(ProofLawFlag::ExactBooleanBitwise);
    // 38: bitand(x, bitnot(x)) -> 0
    out.push(make_ac_unary_self_const(
        38,
        "bitand_bitnot_self",
        EAcOp::BitAnd,
        EUnaryOp::BitNot,
        0,
        fb,
    ));
    // 39: bitor(x, bitnot(x)) -> -1
    out.push(make_ac_unary_self_const(
        39,
        "bitor_bitnot_self",
        EAcOp::BitOr,
        EUnaryOp::BitNot,
        -1,
        fb,
    ));
    // 40: bitxor(x, bitnot(x)) -> -1
    out.push(make_ac_unary_self_const(
        40,
        "bitxor_bitnot_self",
        EAcOp::BitXor,
        EUnaryOp::BitNot,
        -1,
        fb,
    ));
    // 41: bitxor(x, -1) -> bitnot(x)
    out.push(make_ac_const_to_unary(
        41,
        "bitxor_neg_one",
        EAcOp::BitXor,
        -1,
        EUnaryOp::BitNot,
        fb,
    ));
    // 42: bitand(x, bitor(x, y)) -> x
    out.push(make_ac_absorb(
        42,
        "bitand_absorb_bitor",
        EAcOp::BitAnd,
        EAcOp::BitOr,
        fb,
    ));
    // 43: bitor(x, bitand(x, y)) -> x
    out.push(make_ac_absorb(
        43,
        "bitor_absorb_bitand",
        EAcOp::BitOr,
        EAcOp::BitAnd,
        fb,
    ));
    // 44: bitxor(x, bitxor(x, y)) -> y
    out.push(make_bitxor_cancel(fb));
}

fn push_pass4_twos_complement_rules(out: &mut Vec<EGraphRewriteRule>) {
    let fb = Some(ProofLawFlag::ExactBooleanBitwise);
    let nf = RuleGuard::NonFloatClass;
    // 45: add(bitnot(x), 1) -> neg(x)
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let nx = lb.unary(EUnaryOp::BitNot, x);
    let one = lb.const_int(Int::one());
    let lroot = lb.ac_multi(EAcOp::Add, vec![nx, one]);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let rroot = rb.unary(EUnaryOp::Neg, rx);
    out.push(EGraphRewriteRule::from_valid(
        45,
        "add_bitnot_one",
        lb.finish_valid(lroot),
        rb.finish_valid(rroot),
        RewriteSafety::SecretSafe,
        nf,
        fb,
    ));

    // 46: neg(bitnot(x)) -> add(x, 1)
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let bx = lb.unary(EUnaryOp::BitNot, x);
    let lroot = lb.unary(EUnaryOp::Neg, bx);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let rone = rb.const_int(Int::one());
    let rroot = rb.ac_multi(EAcOp::Add, vec![rx, rone]);
    out.push(EGraphRewriteRule::from_valid(
        46,
        "neg_bitnot",
        lb.finish_valid(lroot),
        rb.finish_valid(rroot),
        RewriteSafety::SecretSafe,
        nf,
        fb,
    ));

    // 47: bitnot(neg(x)) -> sub(x, 1)
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let gx = lb.unary(EUnaryOp::Neg, x);
    let lroot = lb.unary(EUnaryOp::BitNot, gx);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let rone = rb.const_int(Int::one());
    let rroot = rb.binary(EBinOp::Sub, rx, rone);
    out.push(EGraphRewriteRule::from_valid(
        47,
        "bitnot_neg",
        lb.finish_valid(lroot),
        rb.finish_valid(rroot),
        RewriteSafety::SecretSafe,
        nf,
        fb,
    ));
}

fn make_ac_unary_self_const(
    id: u32,
    name: &str,
    ac: EAcOp,
    uop: EUnaryOp,
    val: i64,
    flag: Option<ProofLawFlag>,
) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let ux = lb.unary(uop, x);
    let lroot = lb.ac_multi(ac, vec![x, ux]);
    let mut rb = EPatBuilder::new();
    let rk = rb.const_int(Int::from(val));
    EGraphRewriteRule::from_valid(
        id,
        name,
        lb.finish_valid(lroot),
        rb.finish_valid(rk),
        RewriteSafety::PublicOnly,
        RuleGuard::NonFloatClass,
        flag,
    )
}

fn make_ac_const_to_unary(
    id: u32,
    name: &str,
    ac: EAcOp,
    val: i64,
    uop: EUnaryOp,
    flag: Option<ProofLawFlag>,
) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let k = lb.const_int(Int::from(val));
    let lroot = lb.ac_multi(ac, vec![x, k]);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let rroot = rb.unary(uop, rx);
    EGraphRewriteRule::from_valid(
        id,
        name,
        lb.finish_valid(lroot),
        rb.finish_valid(rroot),
        RewriteSafety::SecretSafe,
        RuleGuard::NonFloatClass,
        flag,
    )
}

fn make_ac_absorb(
    id: u32,
    name: &str,
    outer: EAcOp,
    inner: EAcOp,
    flag: Option<ProofLawFlag>,
) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let y = lb.var(1);
    let inner_n = lb.ac_multi(inner, vec![x, y]);
    let lroot = lb.ac_multi(outer, vec![x, inner_n]);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    EGraphRewriteRule::from_valid(
        id,
        name,
        lb.finish_valid(lroot),
        rb.finish_valid(rx),
        RewriteSafety::PublicOnly,
        RuleGuard::NonFloatClass,
        flag,
    )
}

fn make_bitxor_cancel(flag: Option<ProofLawFlag>) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let y = lb.var(1);
    let inner = lb.ac_multi(EAcOp::BitXor, vec![x, y]);
    let lroot = lb.ac_multi(EAcOp::BitXor, vec![x, inner]);
    let mut rb = EPatBuilder::new();
    let ry = rb.var(1);
    EGraphRewriteRule::from_valid(
        44,
        "bitxor_cancel_self",
        lb.finish_valid(lroot),
        rb.finish_valid(ry),
        RewriteSafety::PublicOnly,
        RuleGuard::NonFloatClass,
        flag,
    )
}

fn make_sub_zero_lhs_neg(guard: RuleGuard, flag: Option<ProofLawFlag>) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let z = lb.const_int(Int::zero());
    let x = lb.var(0);
    let lroot = lb.binary(EBinOp::Sub, z, x);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let rroot = rb.unary(EUnaryOp::Neg, rx);
    EGraphRewriteRule::from_valid(
        32,
        "sub_from_zero",
        lb.finish_valid(lroot),
        rb.finish_valid(rroot),
        RewriteSafety::SecretSafe,
        guard,
        flag,
    )
}

fn make_sub_neg_rhs_add(guard: RuleGuard, flag: Option<ProofLawFlag>) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let y = lb.var(1);
    let ny = lb.unary(EUnaryOp::Neg, y);
    let lroot = lb.binary(EBinOp::Sub, x, ny);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let ry = rb.var(1);
    let rroot = rb.ac_multi(EAcOp::Add, vec![rx, ry]);
    EGraphRewriteRule::from_valid(
        33,
        "sub_neg_rhs",
        lb.finish_valid(lroot),
        rb.finish_valid(rroot),
        RewriteSafety::SecretSafe,
        guard,
        flag,
    )
}

fn make_abs_neg(guard: RuleGuard, flag: Option<ProofLawFlag>) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let nx = lb.unary(EUnaryOp::Neg, x);
    let lroot = lb.unary(EUnaryOp::Abs, nx);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let rroot = rb.unary(EUnaryOp::Abs, rx);
    EGraphRewriteRule::from_valid(
        34,
        "abs_neg",
        lb.finish_valid(lroot),
        rb.finish_valid(rroot),
        RewriteSafety::SecretSafe,
        guard,
        flag,
    )
}
