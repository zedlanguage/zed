//! Backward demanded-bits propagation and bypass phase for [`super::demanded_bits`].
//!
//! Tracks `O(V + E)` cross-region lexical captures so values used in any nested
//! child region (`Gamma`/`Theta`/`ElseHandle`/`Lambda`/`Par*`) are conservatively
//! treated as fully demanded (`u64::MAX`), and verifies intra-region topological
//! ordering before running the backward demanded-bits walk.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::{An, DemandedBitsReport, apply_subst, is_bit, set_const};

/// Computes a bitset of values referenced from any region other than their defining region.
pub(super) fn cross_region_uses(m: &ZirModule, pre: &[RegionId]) -> Vec<bool> {
    let mut xuse = vec![false; m.values.len()];
    for &rid in pre {
        let Some(reg) = m.regions.get(rid) else {
            continue;
        };
        let vals = reg.results.iter().chain(
            reg.nodes
                .iter()
                .flat_map(|&n| m.node_inputs(n).unwrap_or(&[])),
        );
        for &v in vals {
            if m.values.get(v).is_some_and(|vd| vd.region != rid)
                && let Some(slot) = xuse.get_mut(v.index())
            {
                *slot = true;
            }
        }
    }
    xuse
}

fn is_region_topo(m: &ZirModule, nodes: &[NodeId]) -> bool {
    let pos: FastHashMap<NodeId, usize> = nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    nodes.iter().enumerate().all(|(i, &n)| {
        m.node_inputs(n).unwrap_or(&[]).iter().all(|&v| {
            !matches!(
                m.values.get(v).map(|vd| vd.origin),
                Some(ValueOrigin::NodeOutput { node: d, .. })
                    if pos.get(&d).is_some_and(|&dp| dp >= i)
            )
        })
    })
}

pub(super) fn demanded_phase(
    m: &mut ZirModule,
    rid: RegionId,
    an: &An,
    xuse: &[bool],
    rpt: &mut DemandedBitsReport,
) -> bool {
    let Some(reg) = m.regions.get(rid) else {
        return false;
    };
    let nodes = reg.nodes.clone();
    if !is_region_topo(m, &nodes) {
        return false;
    }
    let mut dm: FastHashMap<ValueId, u64> = reg.results.iter().map(|&v| (v, u64::MAX)).collect();
    let mut subst = FastHashMap::default();
    for &nid in nodes.iter().rev() {
        let inps = m.node_inputs(nid).unwrap_or(&[]).to_vec();
        let bit_out = match (
            m.nodes.get(nid).map(|n| n.kind),
            m.node_outputs(nid).unwrap_or(&[]),
        ) {
            (Some(NodeKind::Prim(op)), &[ov])
                if is_bit(op) && an.i64(ov) && inps.iter().all(|&v| an.i64(v)) =>
            {
                Some((op, ov))
            }
            _ => None,
        };
        let Some((op, ov)) = bit_out else {
            for &v in &inps {
                dm.insert(v, u64::MAX);
            }
            continue;
        };
        let dem = if xuse.get(ov.index()).copied().unwrap_or(false) {
            u64::MAX
        } else {
            dm.get(&ov).copied().unwrap_or(0)
        };
        if dem != u64::MAX
            && let Some(repl) = demanded_bypass(op, &inps, dem, an)
        {
            *dm.entry(repl).or_insert(0) |= dem;
            subst.insert(ov, repl);
            set_const(m, nid, ov, ConstVal::Unit, ZirType::Unit);
            rpt.masks_narrowed += 1;
            continue;
        }
        prop_demanded(op, &inps, dem, an, &mut dm);
    }
    let chg = !subst.is_empty();
    apply_subst(m, rid, &mut subst);
    chg
}

fn demanded_bypass(op: PrimOp, inps: &[ValueId], dem: u64, an: &An) -> Option<ValueId> {
    let &[a, b] = inps else { return None };
    let (ka, kb) = (an.kb(a), an.kb(b));
    match op {
        PrimOp::BitAnd if (dem & !ka.0 & !kb.1) == 0 => Some(a),
        PrimOp::BitAnd if (dem & !kb.0 & !ka.1) == 0 => Some(b),
        PrimOp::BitOr if (dem & !ka.1 & !kb.0) == 0 => Some(a),
        PrimOp::BitOr if (dem & !kb.1 & !ka.0) == 0 => Some(b),
        PrimOp::BitXor if (dem & !kb.0) == 0 => Some(a),
        PrimOp::BitXor if (dem & !ka.0) == 0 => Some(b),
        _ => None,
    }
}

fn prop_demanded(
    op: PrimOp,
    inps: &[ValueId],
    dem: u64,
    an: &An,
    dm: &mut FastHashMap<ValueId, u64>,
) {
    match (op, inps) {
        (PrimOp::BitAnd, &[a, b]) => {
            *dm.entry(a).or_insert(0) |= dem & !an.kb(b).0;
            *dm.entry(b).or_insert(0) |= dem & !an.kb(a).0;
        }
        (PrimOp::BitOr, &[a, b]) => {
            *dm.entry(a).or_insert(0) |= dem & !an.kb(b).1;
            *dm.entry(b).or_insert(0) |= dem & !an.kb(a).1;
        }
        (PrimOp::BitXor, &[a, b]) => {
            *dm.entry(a).or_insert(0) |= dem;
            *dm.entry(b).or_insert(0) |= dem;
        }
        (PrimOp::BitNot, &[a]) => *dm.entry(a).or_insert(0) |= dem,
        (PrimOp::Shl, &[a, b]) => {
            *dm.entry(a).or_insert(0) |= an.kb(b).shift_k().map_or(u64::MAX, |k| dem >> k);
            dm.insert(b, u64::MAX);
        }
        (PrimOp::Shr, &[a, b]) => {
            let da = an.kb(b).shift_k().map_or(u64::MAX, |k| {
                (dem << k)
                    | if k != 0 && (dem & !(u64::MAX >> k)) != 0 {
                        1u64 << 63
                    } else {
                        0
                    }
            });
            *dm.entry(a).or_insert(0) |= da;
            dm.insert(b, u64::MAX);
        }
        _ => {}
    }
}
