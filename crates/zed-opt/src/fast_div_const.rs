//! Granlund-Montgomery constant-divisor strength reduction for [`ZirModule`].
//!
//! Rewrites pure [`PrimOp::Div`] and [`PrimOp::Mod`] nodes with compile-time
//! positive integer divisors `c >= 2` and proven non-negative bounded
//! `IntInterval` dividends `x in [lo, hi]` (`0 <= lo <= hi <= i64::MAX`):
//!
//! - **Trivial small (`hi < c`)**: `x / c -> 0` and `x % c -> x`.
//! - **Power of two (`c = 2^k`)**: `x / 2^k -> x >> k`, `x % 2^k -> x & (2^k - 1)`.
//! - **General constant (`c >= 3`)**: exact Granlund-Montgomery magic
//!   multiplier `(m, shift)` such that for every `0 <= x <= hi`:
//!   1. `x * m <= i64::MAX` (provably overflow-free in signed 64-bit arithmetic),
//!   2. `floor((x * m) / 2^shift) == floor(x / c)` (exact quotient), and
//!   3. `x - q * c == x % c` (exact remainder, with `0 <= q * c <= x <= i64::MAX`).
//!
//! # Constant-time (`@cryptosafe`) safety
//!
//! Unlike hardware integer division (`idiv`/`sdiv`), whose latency varies with
//! operand magnitude on x86-64 and ARM64, the emitted `Mul` + `Shr` (+ `Sub`)
//! and `Shr` / `BitAnd` sequences are strictly branchless and data-independent.
//! Rewriting inside `@cryptosafe` functions is therefore constant-time safe
//! (and eliminates variable-latency division instructions).
//!
//! # Fail-closed soundness
//!
//! Any dividend with `lo < 0`, missing closed `i64` interval, `Purity != Pure`,
//! non-`Int` type (e.g., `Union([Int, Atom(#divByZero)])`), or where no
//! overflow-free `(m, shift)` exists is left untouched.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, Node, NodeId, NodeKind,
    PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirError, ZirModule, ZirType, validate_module,
};

use crate::int_interval_prop::zir_int_closed_i128;
use crate::loop_record_sroa::neutralize_dead_node;
use crate::wave_o8_util::{
    alloc_value, compute_region_preorder_and_crypto, push_value_pool, rewrite_uses_in_region_tree,
};

/// Exact strength-reduction plan for non-negative bounded division/modulo by `d >= 2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FastDivConstPlan {
    /// Proven `0 <= x <= max_x < d`, so `x / d == 0` and `x % d == x`.
    TrivialSmall,
    /// Power-of-two divisor `d = 2^shift` (`1 <= shift <= 62`, `mask = d - 1`).
    Pow2 {
        /// Right-shift amount `k` where `d == 1 << k`.
        shift: u32,
        /// Bitmask `d - 1` for modulo.
        mask: u64,
    },
    /// Granlund-Montgomery magic multiplier `(multiplier, shift)` guaranteed
    /// exact and `i64`-overflow-free (`max_x * multiplier <= i64::MAX`) for all
    /// `0 <= x <= max_x`.
    MulShift {
        /// Positive magic multiplier `m = ceil(2^shift / d)`.
        multiplier: u64,
        /// Right-shift amount `shift in 1..=62`.
        shift: u32,
    },
}

impl FastDivConstPlan {
    /// Evaluates the strength-reduced quotient for `0 <= x <= max_x`.
    #[must_use]
    pub const fn eval_div(self, x: u64) -> u64 {
        match self {
            Self::TrivialSmall => 0,
            Self::Pow2 { shift, .. } => x >> shift,
            Self::MulShift { multiplier, shift } => (x.wrapping_mul(multiplier)) >> shift,
        }
    }

    /// Evaluates the strength-reduced remainder for `0 <= x <= max_x` and divisor `d`.
    #[must_use]
    pub const fn eval_mod(self, x: u64, d: u64) -> u64 {
        match self {
            Self::TrivialSmall => x,
            Self::Pow2 { mask, .. } => x & mask,
            Self::MulShift { multiplier, shift } => {
                let q = (x.wrapping_mul(multiplier)) >> shift;
                x.wrapping_sub(q.wrapping_mul(d))
            }
        }
    }
}

/// Computes an exact, `i64`-overflow-free [`FastDivConstPlan`] for all
/// `0 <= x <= max_x` and constant divisor `d >= 2`.
///
/// Returns `None` (fail-closed) if `d < 2`, `d > i64::MAX`, `max_x > i64::MAX`,
/// or no `(m, shift)` satisfies both `max_x * m <= i64::MAX` and
/// `max_x * (m * d - 2^shift) < 2^shift`.
#[must_use]
pub const fn compute_fast_div_const_plan(max_x: u64, d: u64) -> Option<FastDivConstPlan> {
    let max_i64_u64 = i64::MAX as u64;
    if d < 2 || d > max_i64_u64 || max_x > max_i64_u64 {
        return None;
    }
    if max_x < d {
        return Some(FastDivConstPlan::TrivialSmall);
    }
    if d.is_power_of_two() {
        return Some(FastDivConstPlan::Pow2 {
            shift: d.trailing_zeros(),
            mask: d - 1,
        });
    }
    let max_u128 = max_x as u128;
    let d_u128 = d as u128;
    let max_i64 = i64::MAX as u128;
    let mut shift = 1_u32;
    while shift <= 62 {
        let two_s = 1_u128 << shift;
        let m = two_s.div_ceil(d_u128);
        if m > max_i64 {
            break;
        }
        let max_prod = max_u128 * m;
        if max_prod > max_i64 {
            break;
        }
        let err = m * d_u128 - two_s;
        if max_u128 * err < two_s {
            return Some(FastDivConstPlan::MulShift {
                multiplier: m as u64,
                shift,
            });
        }
        shift += 1;
    }
    None
}

/// Summary counters returned by [`fast_div_const`] and [`fast_div_const_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FastDivConstReport {
    /// Number of `PrimOp::Div` nodes lowered to `PrimOp::Shr`.
    pub pow2_divs: usize,
    /// Number of `PrimOp::Mod` nodes lowered to `PrimOp::BitAnd`.
    pub pow2_mods: usize,
    /// Number of `PrimOp::Div` nodes lowered to Granlund-Montgomery `Mul` + `Shr`.
    pub mulshift_divs: usize,
    /// Number of `PrimOp::Mod` nodes lowered to `Sub(x, Mul(Shr(Mul(x, m), s), d))`.
    pub mulshift_mods: usize,
    /// Number of `Div`/`Mod` nodes simplified via `0 <= x <= hi < d`.
    pub trivial_small: usize,
    /// Subset of rewrites performed inside `@cryptosafe` regions (constant-time).
    pub cryptosafe_rewritten: usize,
    /// Constant-divisor `Div`/`Mod` nodes skipped (signed, unbounded, or overflow risk).
    pub skipped_unbounded_or_overflow: usize,
}

impl FastDivConstReport {
    /// Returns `true` iff at least one `Div` or `Mod` node was strength-reduced.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.total_rewrites() > 0
    }

    /// Total number of `Div`/`Mod` nodes rewritten.
    #[must_use]
    pub const fn total_rewrites(self) -> usize {
        self.pow2_divs
            + self.pow2_mods
            + self.mulshift_divs
            + self.mulshift_mods
            + self.trivial_small
    }
}

/// Validates `module`, runs [`fast_div_const_validated`] with fail-closed
/// rollback, and re-validates when any rewrite occurred.
///
/// # Errors
/// Returns [`ZirError`] if input or rewritten ZIR fails structural validation.
pub fn fast_div_const(module: &mut ZirModule) -> Result<FastDivConstReport, ZirError> {
    validate_module(module)?;
    let mut candidate = module.clone();
    let report = fast_div_const_validated(&mut candidate);
    if report.changed() {
        validate_module(&candidate)?;
        *module = candidate;
    }
    Ok(report)
}

/// Runs Granlund-Montgomery constant-divisor strength reduction on an
/// already-validated [`ZirModule`] in a single `O(|V| + |E|)` pass.
pub fn fast_div_const_validated(module: &mut ZirModule) -> FastDivConstReport {
    let mut report = FastDivConstReport::default();
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut unit_cid: Option<ConstId> = None;
    for &rid in &preorder {
        let crypto = in_crypto.get(rid.index()).copied().unwrap_or(false);
        rewrite_region(module, rid, crypto, &mut unit_cid, &mut report);
    }
    if report.changed() {
        module.ddg_ranks.clear();
    }
    report
}

struct Candidate {
    is_mod: bool,
    lhs: ValueId,
    out: ValueId,
    lo: u64,
    hi: u64,
    divisor: u64,
    plan: FastDivConstPlan,
}

fn classify_div_mod(
    module: &ZirModule,
    nid: NodeId,
    report: &mut FastDivConstReport,
) -> Option<Candidate> {
    let is_mod = match module.nodes.get(nid)?.kind {
        NodeKind::Prim(PrimOp::Div) => false,
        NodeKind::Prim(PrimOp::Mod) => true,
        _ => return None,
    };
    let &[lhs, rhs] = module.node_inputs(nid)? else {
        return None;
    };
    let &[out] = module.node_outputs(nid)? else {
        return None;
    };
    let out_fact = module.edge_fact(out)?;
    if out_fact.ty != ZirType::Int || out_fact.purity != Purity::Pure {
        return None;
    }
    let (rlo, rhi) = zir_int_closed_i128(module, rhs)?;
    if rlo != rhi || rlo < 2 || rlo > i128::from(i64::MAX) {
        return None;
    }
    let divisor = rlo as u64;
    let Some((lo_i, hi_i)) = zir_int_closed_i128(module, lhs) else {
        report.skipped_unbounded_or_overflow += 1;
        return None;
    };
    if lo_i < 0 || hi_i < lo_i || hi_i > i128::from(i64::MAX) {
        report.skipped_unbounded_or_overflow += 1;
        return None;
    }
    let lo = lo_i as u64;
    let hi = hi_i as u64;
    let Some(plan) = compute_fast_div_const_plan(hi, divisor) else {
        report.skipped_unbounded_or_overflow += 1;
        return None;
    };
    Some(Candidate {
        is_mod,
        lhs,
        out,
        lo,
        hi,
        divisor,
        plan,
    })
}

fn rewrite_region(
    module: &mut ZirModule,
    rid: RegionId,
    crypto: bool,
    unit_cid: &mut Option<ConstId>,
    report: &mut FastDivConstReport,
) {
    let nodes = module
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let mut rebuilt: Option<Vec<NodeId>> = None;
    for (idx, &nid) in nodes.iter().enumerate() {
        let Some(cand) = classify_div_mod(module, nid, report) else {
            if let Some(out) = &mut rebuilt {
                out.push(nid);
            }
            continue;
        };
        let prefix = apply_candidate(module, rid, nid, &cand, unit_cid, crypto, report);
        if !prefix.is_empty() {
            rebuilt
                .get_or_insert_with(|| nodes[..idx].to_vec())
                .extend_from_slice(&prefix);
        }
        if let Some(out) = &mut rebuilt {
            out.push(nid);
        }
    }
    if let Some(new_nodes) = rebuilt
        && let Some(reg) = module.regions.get_mut(rid)
    {
        reg.nodes = new_nodes;
    }
}

fn apply_candidate(
    module: &mut ZirModule,
    rid: RegionId,
    nid: NodeId,
    c: &Candidate,
    unit_cid: &mut Option<ConstId>,
    crypto: bool,
    report: &mut FastDivConstReport,
) -> Vec<NodeId> {
    let prefix = match (c.plan, c.is_mod) {
        (FastDivConstPlan::TrivialSmall, false) => {
            let zero_cid = module.consts.push(ConstVal::Int(Int::from(0_i64)));
            if let Some(node) = module.nodes.get_mut(nid) {
                node.kind = NodeKind::Const(zero_cid);
                node.inputs = IdSpan::EMPTY;
            }
            set_closed_fact(module, c.out, 0, 0);
            report.trivial_small += 1;
            Vec::new()
        }
        (FastDivConstPlan::TrivialSmall, true) => {
            let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
            rewrite_uses_in_region_tree(module, rid, c.out, c.lhs);
            neutralize_dead_node(module, nid, cid);
            report.trivial_small += 1;
            Vec::new()
        }
        (FastDivConstPlan::Pow2 { shift, .. }, false) => {
            let (k_nid, k_val) = emit_int_const(module, rid, i64::from(shift));
            replace_binop_in_place(module, nid, PrimOp::Shr, c.lhs, k_val);
            set_closed_fact(
                module,
                c.out,
                (c.lo >> shift) as i64,
                (c.hi >> shift) as i64,
            );
            report.pow2_divs += 1;
            vec![k_nid]
        }
        (FastDivConstPlan::Pow2 { mask, .. }, true) => {
            let (m_nid, m_val) = emit_int_const(module, rid, mask as i64);
            replace_binop_in_place(module, nid, PrimOp::BitAnd, c.lhs, m_val);
            set_closed_fact(module, c.out, 0, c.hi.min(mask) as i64);
            report.pow2_mods += 1;
            vec![m_nid]
        }
        (FastDivConstPlan::MulShift { multiplier, shift }, _) => {
            apply_mulshift(module, rid, nid, c, (multiplier, shift), report)
        }
    };
    if crypto {
        report.cryptosafe_rewritten += 1;
    }
    prefix
}

fn apply_mulshift(
    module: &mut ZirModule,
    rid: RegionId,
    nid: NodeId,
    c: &Candidate,
    (multiplier, shift): (u64, u32),
    report: &mut FastDivConstReport,
) -> Vec<NodeId> {
    let (mut prefix, prod_val, s_val) = emit_mul_prefix(module, rid, c, multiplier, shift);
    let q_lo = (c.lo / c.divisor) as i64;
    let q_hi = (c.hi / c.divisor) as i64;
    if !c.is_mod {
        replace_binop_in_place(module, nid, PrimOp::Shr, prod_val, s_val);
        set_closed_fact(module, c.out, q_lo, q_hi);
        report.mulshift_divs += 1;
        return prefix;
    }
    let (q_nid, q_val) = emit_int_binop(module, rid, PrimOp::Shr, prod_val, s_val, q_lo, q_hi);
    let (d_nid, d_val) = emit_int_const(module, rid, c.divisor as i64);
    let (qd_nid, qd_val) = emit_int_binop(
        module,
        rid,
        PrimOp::Mul,
        q_val,
        d_val,
        q_lo.saturating_mul(c.divisor as i64),
        q_hi.saturating_mul(c.divisor as i64),
    );
    replace_binop_in_place(module, nid, PrimOp::Sub, c.lhs, qd_val);
    set_closed_fact(module, c.out, 0, c.hi.min(c.divisor - 1) as i64);
    prefix.extend_from_slice(&[q_nid, d_nid, qd_nid]);
    report.mulshift_mods += 1;
    prefix
}

fn emit_mul_prefix(
    module: &mut ZirModule,
    rid: RegionId,
    c: &Candidate,
    multiplier: u64,
    shift: u32,
) -> (Vec<NodeId>, ValueId, ValueId) {
    let (m_nid, m_val) = emit_int_const(module, rid, multiplier as i64);
    let prod_lo = (c.lo as u128 * multiplier as u128) as i64;
    let prod_hi = (c.hi as u128 * multiplier as u128) as i64;
    let (mul_nid, prod_val) =
        emit_int_binop(module, rid, PrimOp::Mul, c.lhs, m_val, prod_lo, prod_hi);
    let (s_nid, s_val) = emit_int_const(module, rid, i64::from(shift));
    (vec![m_nid, mul_nid, s_nid], prod_val, s_val)
}

fn closed_int_fact(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn set_closed_fact(module: &mut ZirModule, vid: ValueId, lo: i64, hi: i64) {
    if let Some(slot) = module.edge_facts.get_mut(vid.index()) {
        *slot = closed_int_fact(lo, hi);
    }
}

fn replace_binop_in_place(
    module: &mut ZirModule,
    nid: NodeId,
    op: PrimOp,
    lhs: ValueId,
    rhs: ValueId,
) {
    let inputs = push_value_pool(module, &[lhs, rhs]);
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Prim(op);
        node.inputs = inputs;
    }
}

fn emit_int_const(module: &mut ZirModule, rid: RegionId, val: i64) -> (NodeId, ValueId) {
    let cid = module.consts.push(ConstVal::Int(Int::from(val)));
    let next_nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let vid = alloc_value(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: next_nid,
            index: 0,
        },
        closed_int_fact(val, val),
    );
    let outputs = push_value_pool(module, &[vid]);
    let nid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Const(cid),
        inputs: IdSpan::EMPTY,
        outputs,
    });
    module.node_spans.push(Span::synthetic());
    (nid, vid)
}

fn emit_int_binop(
    module: &mut ZirModule,
    rid: RegionId,
    op: PrimOp,
    lhs: ValueId,
    rhs: ValueId,
    lo: i64,
    hi: i64,
) -> (NodeId, ValueId) {
    let inputs = push_value_pool(module, &[lhs, rhs]);
    let next_nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let vid = alloc_value(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: next_nid,
            index: 0,
        },
        closed_int_fact(lo, hi),
    );
    let outputs = push_value_pool(module, &[vid]);
    let nid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Prim(op),
        inputs,
        outputs,
    });
    module.node_spans.push(Span::synthetic());
    (nid, vid)
}

#[cfg(test)]
#[path = "fast_div_const/tests.rs"]
mod tests;
