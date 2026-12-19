//! `DemandedBits` & `KnownBits` bitwise narrowing pass (`O(V + E)`).
//!
//! Narrows redundant `BitAnd`, `BitOr`, `BitXor`, `BitNot`, `Shl`, and `Shr` masks and
//! algebraic bit-identities when operands and results are provably unboxed `Int64`
//! (`EdgeFact.domain` within `i64::MIN..=i64::MAX` or `i64` `ConstVal::Int`) and
//! outside `@cryptosafe` regions.

#![forbid(unsafe_code)]

#[path = "demanded_bits_phase.rs"]
mod phase;

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId,
    ValueOrigin, ZirError, ZirModule, ZirType, validate_module,
};

use crate::wave_o8_util::{
    alloc_value, compute_region_preorder_and_crypto, domain_i128_bounds_of, push_value_pool,
    rewrite_uses_map_in_region_tree,
};

/// Summary metrics returned by [`narrow_demanded_bits`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DemandedBitsReport {
    /// Non-`@cryptosafe` regions analyzed.
    pub regions_inspected: usize,
    /// `@cryptosafe` regions skipped.
    pub cryptosafe_skipped: usize,
    /// Redundant masks, shifts, or dead operands narrowed.
    pub masks_narrowed: usize,
    /// Algebraic bitwise identities folded.
    pub identities_folded: usize,
    /// Bitwise nodes collapsed to exact `i64` constants.
    pub constants_folded: usize,
}

impl DemandedBitsReport {
    /// Returns `true` when at least one rewrite was applied.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.masks_narrowed > 0 || self.identities_folded > 0 || self.constants_folded > 0
    }
}

/// Validates `module`, narrows redundant unboxed `Int64` bitwise ops outside
/// `@cryptosafe` regions, and re-validates on change.
///
/// # Errors
/// Returns [`ZirError`] if validation fails before or after rewriting.
pub fn narrow_demanded_bits(module: &mut ZirModule) -> Result<DemandedBitsReport, ZirError> {
    validate_module(module)?;
    let rpt = run_inner(module);
    if rpt.changed() {
        validate_module(module)?;
    }
    Ok(rpt)
}

/// Runs `DemandedBits` narrowing on an already-validated [`ZirModule`], rolling back
/// cleanly if validation rejects the result.
pub fn narrow_demanded_bits_validated(module: &mut ZirModule) -> DemandedBitsReport {
    let snap = module.clone();
    let rpt = run_inner(module);
    if rpt.changed() && validate_module(module).is_err() {
        *module = snap;
        return DemandedBitsReport::default();
    }
    rpt
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Kb(pub(super) u64, pub(super) u64);

impl Kb {
    pub(super) const fn exact(self) -> Option<i64> {
        if (self.0 | self.1) == u64::MAX {
            Some(self.1 as i64)
        } else {
            None
        }
    }
    pub(super) const fn shift_k(self) -> Option<u32> {
        match self.exact() {
            Some(v) if v >= 0 && v <= 63 => Some(v as u32),
            _ => None,
        }
    }
    const fn meet(self, o: Self) -> Self {
        let (z, one) = (self.0 | o.0, self.1 | o.1);
        if (z & one) != 0 { self } else { Self(z, one) }
    }
    fn from_bounds(lo: i64, hi: i64) -> Self {
        if lo == hi {
            return Self(!(lo as u64), lo as u64);
        }
        if (lo >= 0) == (hi >= 0) {
            let lz = ((lo as u64) ^ (hi as u64)).leading_zeros();
            let pfx = if lz == 0 { 0 } else { u64::MAX << (64 - lz) };
            return Self(!(lo as u64) & pfx, (lo as u64) & pfx);
        }
        Self::default()
    }
}

pub(super) struct An(Vec<bool>, Vec<Kb>);
impl An {
    pub(super) fn i64(&self, v: ValueId) -> bool {
        self.0.get(v.index()).copied().unwrap_or(false)
    }
    pub(super) fn kb(&self, v: ValueId) -> Kb {
        self.1.get(v.index()).copied().unwrap_or_default()
    }
}

pub(super) fn is_bit(op: PrimOp) -> bool {
    use PrimOp::{BitAnd, BitNot, BitOr, BitXor, Shl, Shr};
    matches!(op, BitAnd | BitOr | BitXor | BitNot | Shl | Shr)
}

fn run_inner(m: &mut ZirModule) -> DemandedBitsReport {
    let (pre, crypto) = compute_region_preorder_and_crypto(m);
    let mut rpt = DemandedBitsReport::default();
    for &rid in &pre {
        if crypto[rid.index()] {
            rpt.cryptosafe_skipped += 1;
        } else {
            rpt.regions_inspected += 1;
        }
    }
    for _ in 0..3 {
        let (before, an, mut chg) = (rpt, compute_kb(m, &pre, &crypto), false);
        for &rid in &pre {
            chg |= !crypto[rid.index()] && exact_phase(m, rid, &an, &mut rpt);
        }
        if !chg {
            let xuse = phase::cross_region_uses(m, &pre);
            for &rid in &pre {
                chg |= !crypto[rid.index()] && phase::demanded_phase(m, rid, &an, &xuse, &mut rpt);
            }
        }
        if !chg || rpt == before {
            break;
        }
    }
    if rpt.changed() {
        m.ddg_ranks.clear();
    }
    rpt
}

fn compute_kb(m: &ZirModule, pre: &[RegionId], crypto: &[bool]) -> An {
    let n = m.values.len();
    let (mut is_i64, mut kb) = (vec![false; n], vec![Kb::default(); n]);
    for idx in 0..n {
        let vid = ValueId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(f) = m.edge_fact(vid)
            && f.ty == ZirType::Int
            && f.purity == Purity::Pure
            && let Some((lo, hi)) = domain_i128_bounds_of(m, vid)
            && lo >= i128::from(i64::MIN)
            && hi <= i128::from(i64::MAX)
        {
            is_i64[idx] = true;
            kb[idx] = Kb::from_bounds(lo as i64, hi as i64);
        }
    }
    for &rid in pre {
        if !crypto[rid.index()]
            && let Some(reg) = m.regions.get(rid)
        {
            for &nid in &reg.nodes {
                update_kb(m, nid, &mut is_i64, &mut kb);
            }
        }
    }
    An(is_i64, kb)
}

fn update_kb(m: &ZirModule, nid: NodeId, is_i64: &mut [bool], kb: &mut [Kb]) {
    let [ov] = *m.node_outputs(nid).unwrap_or(&[]) else {
        return;
    };
    let Some(kind) = m.nodes.get(nid).map(|n| n.kind) else {
        return;
    };
    let oi = ov.index();
    match (kind, m.node_inputs(nid).unwrap_or(&[])) {
        (NodeKind::Const(cid), _) => {
            if let Some(ConstVal::Int(n)) = m.consts.get(cid)
                && let Some(v) = n.to_i64()
            {
                is_i64[oi] = true;
                kb[oi] = Kb(!(v as u64), v as u64);
            }
        }
        (NodeKind::Prim(PrimOp::BitNot), &[a]) if is_i64[a.index()] => {
            is_i64[oi] = true;
            kb[oi] = kb[oi].meet(Kb(kb[a.index()].1, kb[a.index()].0));
        }
        (NodeKind::Prim(op @ (PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor)), &[a, b])
            if is_i64[a.index()] && is_i64[b.index()] =>
        {
            let (ka, kb_) = (kb[a.index()], kb[b.index()]);
            let res = match op {
                PrimOp::BitAnd => Kb(ka.0 | kb_.0, ka.1 & kb_.1),
                PrimOp::BitOr => Kb(ka.0 & kb_.0, ka.1 | kb_.1),
                _ => Kb(
                    (ka.0 & kb_.0) | (ka.1 & kb_.1),
                    (ka.0 & kb_.1) | (ka.1 & kb_.0),
                ),
            };
            is_i64[oi] = true;
            kb[oi] = kb[oi].meet(res);
        }
        (NodeKind::Prim(PrimOp::Shr), &[a, b]) if is_i64[a.index()] => {
            if let Some(k) = kb[b.index()].shift_k() {
                let (ka, hi) = (kb[a.index()], if k == 0 { 0 } else { !(u64::MAX >> k) });
                let zs = if (ka.0 >> 63) != 0 { hi } else { 0 };
                let os = if (ka.1 >> 63) != 0 { hi } else { 0 };
                is_i64[oi] = true;
                kb[oi] = kb[oi].meet(Kb((ka.0 >> k) | zs, (ka.1 >> k) | os));
            }
        }
        (NodeKind::Prim(PrimOp::Shl), &[a, b]) if is_i64[a.index()] && is_i64[oi] => {
            if let Some(k) = kb[b.index()].shift_k() {
                let (ka, lz) = (kb[a.index()], if k == 0 { 0 } else { (1u64 << k) - 1 });
                kb[oi] = kb[oi].meet(Kb((ka.0 << k) | lz, ka.1 << k));
            }
        }
        _ => {}
    }
}

pub(super) fn apply_subst(
    m: &mut ZirModule,
    rid: RegionId,
    subst: &mut FastHashMap<ValueId, ValueId>,
) {
    if subst.is_empty() {
        return;
    }
    for k in subst.keys().copied().collect::<Vec<_>>() {
        let (mut cur, mut n) = (subst[&k], 0);
        while let Some(&nxt) = subst.get(&cur)
            && n < 32
        {
            cur = nxt;
            n += 1;
        }
        subst.insert(k, cur);
    }
    rewrite_uses_map_in_region_tree(m, rid, subst);
}

fn exact_phase(m: &mut ZirModule, rid: RegionId, an: &An, rpt: &mut DemandedBitsReport) -> bool {
    let nodes = m
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let (mut subst, mut ins, mut chg) = (FastHashMap::default(), Vec::new(), false);
    for (idx, &nid) in nodes.iter().enumerate() {
        let Some(NodeKind::Prim(op)) = m.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let [ov] = *m.node_outputs(nid).unwrap_or(&[]) else {
            continue;
        };
        let inps = m.node_inputs(nid).unwrap_or(&[]).to_vec();
        if !is_bit(op) || !an.i64(ov) || !inps.iter().all(|&v| an.i64(v)) {
            continue;
        }
        if let Some(c) = an.kb(ov).exact() {
            set_const(m, nid, ov, ConstVal::Int(Int::from(c)), ZirType::Int);
            rpt.constants_folded += 1;
            chg = true;
        } else if let Some(repl) = exact_id(m, op, &inps, an) {
            subst.insert(ov, repl);
            set_const(m, nid, ov, ConstVal::Unit, ZirType::Unit);
            rpt.identities_folded += 1;
            chg = true;
        } else if op == PrimOp::BitXor && inps.len() == 2 && inps[0] == inps[1] {
            set_const(m, nid, ov, ConstVal::Int(Int::from(0)), ZirType::Int);
            rpt.identities_folded += 1;
            chg = true;
        } else if let Some((base, mc)) = merge_nested(m, op, &inps, an) {
            let cid = m.consts.push(ConstVal::Int(Int::from(mc)));
            let node = NodeId(u32::try_from(m.nodes.len()).unwrap_or(u32::MAX));
            let cvid = alloc_value(
                m,
                rid,
                ValueOrigin::NodeOutput { node, index: 0 },
                EdgeFact::typed(ZirType::Int),
            );
            let outputs = push_value_pool(m, &[cvid]);
            let inputs = IdSpan::new(0, 0);
            let _ = m.nodes.push(Node {
                kind: NodeKind::Const(cid),
                region: rid,
                inputs,
                outputs,
            });
            m.node_spans.push(Span::synthetic());
            let ispan = push_value_pool(m, &[base, cvid]);
            if let Some(n) = m.nodes.get_mut(nid) {
                n.inputs = ispan;
            }
            ins.push((idx, node));
            rpt.masks_narrowed += 1;
            chg = true;
        }
    }
    if !ins.is_empty()
        && let Some(reg) = m.regions.get_mut(rid)
    {
        let (mut rb, mut p) = (Vec::with_capacity(nodes.len() + ins.len()), 0);
        for (i, &nid) in nodes.iter().enumerate() {
            while p < ins.len() && ins[p].0 == i {
                rb.push(ins[p].1);
                p += 1;
            }
            rb.push(nid);
        }
        reg.nodes = rb;
    }
    apply_subst(m, rid, &mut subst);
    chg
}

fn exact_id(m: &ZirModule, op: PrimOp, inps: &[ValueId], an: &An) -> Option<ValueId> {
    match (op, inps) {
        (PrimOp::BitNot, &[a]) => {
            let ValueOrigin::NodeOutput { node: inner, .. } = m.values.get(a)?.origin else {
                return None;
            };
            (m.nodes.get(inner)?.kind == NodeKind::Prim(PrimOp::BitNot))
                .then(|| m.node_inputs(inner).unwrap_or(&[]).first().copied())
                .flatten()
                .filter(|&v| an.i64(v))
        }
        (PrimOp::BitAnd, &[a, b]) if a == b || ((!an.kb(a).0) & !an.kb(b).1) == 0 => Some(a),
        (PrimOp::BitAnd, &[a, b]) if ((!an.kb(b).0) & !an.kb(a).1) == 0 => Some(b),
        (PrimOp::BitOr, &[a, b]) if a == b || ((!an.kb(a).1) & !an.kb(b).0) == 0 => Some(a),
        (PrimOp::BitOr, &[a, b]) if ((!an.kb(b).1) & !an.kb(a).0) == 0 => Some(b),
        (PrimOp::BitXor, &[a, b]) if an.kb(b).0 == u64::MAX => Some(a),
        (PrimOp::BitXor, &[a, b]) if an.kb(a).0 == u64::MAX => Some(b),
        (PrimOp::Shl | PrimOp::Shr, &[a, b]) if an.kb(b).exact() == Some(0) => Some(a),
        _ => None,
    }
}

fn merge_nested(m: &ZirModule, op: PrimOp, inps: &[ValueId], an: &An) -> Option<(ValueId, i64)> {
    let &[a, b] = inps else { return None };
    let c2 = an.kb(b).exact()?;
    let ValueOrigin::NodeOutput { node: inner, .. } = m.values.get(a)?.origin else {
        return None;
    };
    if m.nodes.get(inner)?.kind != NodeKind::Prim(op) {
        return None;
    }
    let &[x, k1] = m.node_inputs(inner).unwrap_or(&[]) else {
        return None;
    };
    let c1 = an.i64(x).then(|| an.kb(k1).exact()).flatten()?;
    match op {
        PrimOp::BitAnd => Some((x, c1 & c2)),
        PrimOp::BitOr => Some((x, c1 | c2)),
        PrimOp::Shl | PrimOp::Shr
            if (0..=63).contains(&c1) && (0..=63).contains(&c2) && c1 + c2 <= 63 =>
        {
            Some((x, c1 + c2))
        }
        _ => None,
    }
}

pub(super) fn set_const(m: &mut ZirModule, nid: NodeId, ov: ValueId, val: ConstVal, ty: ZirType) {
    let cid = m.consts.push(val);
    if let Some(n) = m.nodes.get_mut(nid) {
        (n.kind, n.inputs) = (NodeKind::Const(cid), IdSpan::new(0, 0));
    }
    if let Some(ef) = m.edge_facts.get_mut(ov.index()) {
        *ef = EdgeFact::typed(ty);
    }
}
