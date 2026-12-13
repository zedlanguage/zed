//! Standard weakly term-acyclic algebraic, Boolean, bitwise, `ctselect`,
//! factoring, opt-in float, and distributive rewrite catalogs
//! (`R7-02a/ematch-rules`).

#![forbid(unsafe_code)]

use zed_num::{CanonF64, Int};

use super::analysis::RewriteSafety;
use super::node::{EAcOp, EBinOp, EUnaryOp};
use super::pat::EPatBuilder;
use super::rules::{EGraphRewriteRule, ProofLawFlag, RuleGuard};

/// Returns the standard weakly term-acyclic catalog of exact integer, Boolean,
/// bitwise, `ctselect`, factoring, and opt-in `ApproxOrReals` float rules.
#[must_use]
pub fn standard_algebraic_rules() -> Vec<EGraphRewriteRule> {
    let mut rules = Vec::with_capacity(47);
    push_int_ring_rules(&mut rules);
    push_int_factor_rules(&mut rules);
    push_bitwise_rules(&mut rules);
    push_select_rules(&mut rules);
    push_float_approx_rules(&mut rules);
    push_pass2_rules(&mut rules);
    super::rules_catalog_pass4::push_pass4_rules(&mut rules);
    rules
}

/// Returns the optional expanding distributive rule
/// `a * (b + c) -> a * b + a * c` (gated by [`ProofLawFlag::Distributive`]).
#[must_use]
pub fn distributive_rule() -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let a = lb.var(0);
    let b = lb.var(1);
    let c = lb.var(2);
    let sum = lb.ac_multi(EAcOp::Add, vec![b, c]);
    let root = lb.ac_multi(EAcOp::Mul, vec![a, sum]);
    let lhs = lb.finish_valid(root);

    let mut rb = EPatBuilder::new();
    let ra = rb.var(0);
    let rbv = rb.var(1);
    let rcv = rb.var(2);
    let ab = rb.ac_multi(EAcOp::Mul, vec![ra, rbv]);
    let ac = rb.ac_multi(EAcOp::Mul, vec![ra, rcv]);
    let rroot = rb.ac_multi(EAcOp::Add, vec![ab, ac]);
    let rhs = rb.finish_valid(rroot);

    EGraphRewriteRule::from_valid(
        100,
        "mul_distribute_add",
        lhs,
        rhs,
        RewriteSafety::SecretSafe,
        RuleGuard::NonFloatClass,
        Some(ProofLawFlag::Distributive),
    )
}

fn push_int_ring_rules(out: &mut Vec<EGraphRewriteRule>) {
    let flag = Some(ProofLawFlag::ExactInteger);
    let guard = RuleGuard::NonFloatClass;
    out.push(make_ac_const_to_var(
        1,
        "add_zero",
        EAcOp::Add,
        Int::zero(),
        RewriteSafety::SecretSafe,
        guard,
        flag,
    ));
    out.push(make_ac_const_to_var(
        2,
        "mul_one",
        EAcOp::Mul,
        Int::one(),
        RewriteSafety::SecretSafe,
        guard,
        flag,
    ));
    out.push(make_ac_const_to_const(
        3,
        "mul_zero",
        EAcOp::Mul,
        Int::zero(),
        RewriteSafety::PublicOnly,
        guard,
        flag,
    ));
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let root = lb.binary(EBinOp::Sub, x, x);
    let lhs = lb.finish_valid(root);
    let mut rb = EPatBuilder::new();
    let z = rb.const_int(Int::zero());
    let rhs = rb.finish_valid(z);
    out.push(EGraphRewriteRule::from_valid(
        4,
        "sub_self",
        lhs,
        rhs,
        RewriteSafety::SecretSafe,
        guard,
        flag,
    ));
    out.push(make_double_unary_rule(
        5,
        "neg_neg",
        EUnaryOp::Neg,
        false,
        guard,
        flag,
    ));
    out.push(make_double_unary_rule(
        6,
        "abs_abs",
        EUnaryOp::Abs,
        true,
        guard,
        flag,
    ));
}

fn push_int_factor_rules(out: &mut Vec<EGraphRewriteRule>) {
    let flag = Some(ProofLawFlag::ExactInteger);
    let guard = RuleGuard::NonFloatClass;
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let root = lb.ac_multi(EAcOp::Add, vec![x, x]);
    let lhs = lb.finish_valid(root);
    let mut rb = EPatBuilder::new();
    let two = rb.const_int(Int::from(2));
    let rx = rb.var(0);
    let rroot = rb.ac_multi(EAcOp::Mul, vec![two, rx]);
    let rhs = rb.finish_valid(rroot);
    out.push(EGraphRewriteRule::from_valid(
        7,
        "add_self_double",
        lhs,
        rhs,
        RewriteSafety::SecretSafe,
        guard,
        flag,
    ));

    let mut flb = EPatBuilder::new();
    let a = flb.var(0);
    let b = flb.var(1);
    let c = flb.var(2);
    let ab = flb.ac_multi(EAcOp::Mul, vec![a, b]);
    let ac = flb.ac_multi(EAcOp::Mul, vec![a, c]);
    let froot = flb.ac_multi(EAcOp::Add, vec![ab, ac]);
    let flhs = flb.finish_valid(froot);
    let mut frb = EPatBuilder::new();
    let ra = frb.var(0);
    let rbv = frb.var(1);
    let rcv = frb.var(2);
    let sum = frb.ac_multi(EAcOp::Add, vec![rbv, rcv]);
    let frroot = frb.ac_multi(EAcOp::Mul, vec![ra, sum]);
    let frhs = frb.finish_valid(frroot);
    out.push(EGraphRewriteRule::from_valid(
        16,
        "factor_mul_add",
        flhs,
        frhs,
        RewriteSafety::SecretSafe,
        guard,
        flag,
    ));
}

fn push_bitwise_rules(out: &mut Vec<EGraphRewriteRule>) {
    let flag = Some(ProofLawFlag::ExactBooleanBitwise);
    let guard = RuleGuard::Always;
    for (id, name, op) in [
        (8, "bitand_self", EAcOp::BitAnd),
        (9, "bitor_self", EAcOp::BitOr),
    ] {
        let mut lb = EPatBuilder::new();
        let x = lb.var(0);
        let root = lb.ac_multi(op, vec![x, x]);
        let lhs = lb.finish_valid(root);
        let mut rb = EPatBuilder::new();
        let rx = rb.var(0);
        let rhs = rb.finish_valid(rx);
        out.push(EGraphRewriteRule::from_valid(
            id,
            name,
            lhs,
            rhs,
            RewriteSafety::SecretSafe,
            guard,
            flag,
        ));
    }
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let root = lb.ac_multi(EAcOp::BitXor, vec![x, x]);
    let lhs = lb.finish_valid(root);
    let mut rb = EPatBuilder::new();
    let z = rb.const_int(Int::zero());
    let rhs = rb.finish_valid(z);
    out.push(EGraphRewriteRule::from_valid(
        10,
        "bitxor_self",
        lhs,
        rhs,
        RewriteSafety::SecretSafe,
        RuleGuard::NonFloatClass,
        flag,
    ));
    out.push(make_double_unary_rule(
        11,
        "not_not",
        EUnaryOp::Not,
        false,
        guard,
        flag,
    ));
    let mut alb = EPatBuilder::new();
    let ax = alb.var(0);
    let af = alb.const_bool(false);
    let aroot = alb.ac_multi(EAcOp::And, vec![ax, af]);
    let alhs = alb.finish_valid(aroot);
    let mut arb = EPatBuilder::new();
    let rf = arb.const_bool(false);
    let arhs = arb.finish_valid(rf);
    out.push(EGraphRewriteRule::from_valid(
        12,
        "and_false",
        alhs,
        arhs,
        RewriteSafety::PublicOnly,
        guard,
        flag,
    ));
}

fn push_select_rules(out: &mut Vec<EGraphRewriteRule>) {
    let flag = Some(ProofLawFlag::ExactBooleanBitwise);
    let guard = RuleGuard::Always;
    let mut lb = EPatBuilder::new();
    let c = lb.var(0);
    let x = lb.var(1);
    let root = lb.ct_select(c, x, x);
    let lhs = lb.finish_valid(root);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(1);
    let rhs = rb.finish_valid(rx);
    out.push(EGraphRewriteRule::from_valid(
        13,
        "ctselect_same",
        lhs,
        rhs,
        RewriteSafety::SecretSafe,
        guard,
        flag,
    ));
    for (id, name, cond_val, pick_var) in [
        (14, "ctselect_true", true, 0u32),
        (15, "ctselect_false", false, 1u32),
    ] {
        let mut slb = EPatBuilder::new();
        let sc = slb.const_bool(cond_val);
        let sa = slb.var(0);
        let sb = slb.var(1);
        let sroot = slb.ct_select(sc, sa, sb);
        let slhs = slb.finish_valid(sroot);
        let mut srb = EPatBuilder::new();
        let picked = srb.var(pick_var);
        let srhs = srb.finish_valid(picked);
        out.push(EGraphRewriteRule::from_valid(
            id,
            name,
            slhs,
            srhs,
            RewriteSafety::PublicOnly,
            guard,
            flag,
        ));
    }
}

fn push_float_approx_rules(out: &mut Vec<EGraphRewriteRule>) {
    let flag = Some(ProofLawFlag::ApproxOrReals);
    for (id, name, op, lit) in [
        (17, "float_add_zero", EAcOp::Add, 0.0_f64),
        (18, "float_mul_one", EAcOp::Mul, 1.0_f64),
    ] {
        let mut lb = EPatBuilder::new();
        let x = lb.var(0);
        let k = lb.const_f64(CanonF64::new(lit));
        let root = lb.ac_multi(op, vec![x, k]);
        let lhs = lb.finish_valid(root);
        let mut rb = EPatBuilder::new();
        let rx = rb.var(0);
        let rhs = rb.finish_valid(rx);
        out.push(EGraphRewriteRule::from_valid(
            id,
            name,
            lhs,
            rhs,
            RewriteSafety::SecretSafe,
            RuleGuard::FloatClassOnly,
            flag,
        ));
    }
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let root = lb.binary(EBinOp::Sub, x, x);
    let lhs = lb.finish_valid(root);
    let mut rb = EPatBuilder::new();
    let z = rb.const_f64(CanonF64::new(0.0));
    let rhs = rb.finish_valid(z);
    out.push(EGraphRewriteRule::from_valid(
        19,
        "float_sub_self",
        lhs,
        rhs,
        RewriteSafety::SecretSafe,
        RuleGuard::FloatClassOnly,
        flag,
    ));
}

fn make_ac_const_to_var(
    id: u32,
    name: &str,
    op: EAcOp,
    val: Int,
    safety: RewriteSafety,
    guard: RuleGuard,
    flag: Option<ProofLawFlag>,
) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let k = lb.const_int(val);
    let root = lb.ac_multi(op, vec![x, k]);
    let lhs = lb.finish_valid(root);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let rhs = rb.finish_valid(rx);
    EGraphRewriteRule::from_valid(id, name, lhs, rhs, safety, guard, flag)
}

fn make_ac_const_to_const(
    id: u32,
    name: &str,
    op: EAcOp,
    val: Int,
    safety: RewriteSafety,
    guard: RuleGuard,
    flag: Option<ProofLawFlag>,
) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let k = lb.const_int(val.clone());
    let root = lb.ac_multi(op, vec![x, k]);
    let lhs = lb.finish_valid(root);
    let mut rb = EPatBuilder::new();
    let rk = rb.const_int(val);
    let rhs = rb.finish_valid(rk);
    EGraphRewriteRule::from_valid(id, name, lhs, rhs, safety, guard, flag)
}

fn make_double_unary_rule(
    id: u32,
    name: &str,
    op: EUnaryOp,
    keep_one: bool,
    guard: RuleGuard,
    flag: Option<ProofLawFlag>,
) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let inner = lb.unary(op, x);
    let outer = lb.unary(op, inner);
    let lhs = lb.finish_valid(outer);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let rroot = if keep_one { rb.unary(op, rx) } else { rx };
    let rhs = rb.finish_valid(rroot);
    EGraphRewriteRule::from_valid(id, name, lhs, rhs, RewriteSafety::SecretSafe, guard, flag)
}

fn push_pass2_rules(out: &mut Vec<EGraphRewriteRule>) {
    let (fi, fb, nf) = (
        Some(ProofLawFlag::ExactInteger),
        Some(ProofLawFlag::ExactBooleanBitwise),
        RuleGuard::NonFloatClass,
    );
    out.push(make_double_unary_rule(
        21,
        "bitnot_bitnot",
        EUnaryOp::BitNot,
        false,
        nf,
        fb,
    ));
    for (id, name, op, flag) in [
        (20, "sub_zero", EBinOp::Sub, fi),
        (27, "shl_zero", EBinOp::Shl, fb),
        (28, "shr_zero", EBinOp::Shr, fb),
    ] {
        out.push(make_bin_const_to_var(id, name, op, Int::zero(), nf, flag));
    }
    for (id, name, op, val) in [
        (22, "bitand_zero", EAcOp::BitAnd, 0i64),
        (25, "bitor_neg_one", EAcOp::BitOr, -1i64),
    ] {
        out.push(make_ac_const_to_const(
            id,
            name,
            op,
            Int::from(val),
            RewriteSafety::PublicOnly,
            nf,
            fb,
        ));
    }
    for (id, name, op, val) in [
        (23, "bitand_neg_one", EAcOp::BitAnd, -1i64),
        (24, "bitor_zero", EAcOp::BitOr, 0i64),
        (26, "bitxor_zero", EAcOp::BitXor, 0i64),
    ] {
        out.push(make_ac_const_to_var(
            id,
            name,
            op,
            Int::from(val),
            RewriteSafety::SecretSafe,
            nf,
            fb,
        ));
    }
    for (id, name, op) in [(29, "min_self", EAcOp::Min), (30, "max_self", EAcOp::Max)] {
        let mut lb = EPatBuilder::new();
        let x = lb.var(0);
        let root = lb.ac_multi(op, vec![x, x]);
        let mut rb = EPatBuilder::new();
        let rx = rb.var(0);
        out.push(EGraphRewriteRule::from_valid(
            id,
            name,
            lb.finish_valid(root),
            rb.finish_valid(rx),
            RewriteSafety::SecretSafe,
            nf,
            fi,
        ));
    }
    out.sort_by_key(|r| r.id);
}

fn make_bin_const_to_var(
    id: u32,
    name: &str,
    op: EBinOp,
    val: Int,
    guard: RuleGuard,
    flag: Option<ProofLawFlag>,
) -> EGraphRewriteRule {
    let mut lb = EPatBuilder::new();
    let x = lb.var(0);
    let k = lb.const_int(val);
    let root = lb.binary(op, x, k);
    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    EGraphRewriteRule::from_valid(
        id,
        name,
        lb.finish_valid(root),
        rb.finish_valid(rx),
        RewriteSafety::SecretSafe,
        guard,
        flag,
    )
}
