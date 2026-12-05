//! Single-pass `O(V)` known-array-length dataflow analysis for
//! [`crate::converge::analyze_safety`], enforcing sound branch intersection on
//! `Gamma` and inductive back-edge preservation on `Theta`.

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::analyze::{
    def_of, gamma_brs, match_int_const, node_ins, node_kind, node_outs, peel_load_param,
    push_all_child_regions, region_nodes, resolve_in_region,
};

enum LenStep {
    Region { rid: RegionId, idx: usize },
    FinishGamma(NodeId),
}

fn lookup_len(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    lens: &FastHashMap<ValueId, usize>,
    val: ValueId,
) -> Option<usize> {
    lens.get(&peel_load_param(module, def_node, val)).copied()
}

pub(crate) fn array_idx_in_bounds(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    known_lens: &FastHashMap<ValueId, usize>,
    arr_val: ValueId,
    idx_val: ValueId,
) -> bool {
    match_int_const(module, def_node, idx_val)
        .and_then(|i| usize::try_from(i).ok())
        .is_some_and(|idx| {
            let arr = peel_load_param(module, def_node, arr_val);
            known_lens.get(&arr).is_some_and(|&len| idx < len)
        })
}

/// Computes proven lower-bound lengths (`len(v) >= k`) for array values in
/// `root` in strict `O(V)` time via `FastHashMap<ValueId, usize>`.
pub(crate) fn collect_known_array_lens(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    root: RegionId,
) -> FastHashMap<ValueId, usize> {
    let mut lens: FastHashMap<ValueId, usize> = FastHashMap::default();
    let mut stack = vec![LenStep::Region { rid: root, idx: 0 }];
    while let Some(step) = stack.pop() {
        match step {
            LenStep::Region { rid, idx } => {
                step_region_array_lens(module, def_node, rid, idx, &mut lens, &mut stack);
            }
            LenStep::FinishGamma(nid) => {
                finish_gamma_array_lens(module, def_node, nid, &mut lens);
            }
        }
    }
    lens
}

fn step_region_array_lens(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    rid: RegionId,
    start: usize,
    lens: &mut FastHashMap<ValueId, usize>,
    stack: &mut Vec<LenStep>,
) {
    let nodes = region_nodes(module, rid);
    for (offset, &nid) in nodes[start..].iter().enumerate() {
        let next_idx = start + offset + 1;
        let ins = node_ins(module, nid);
        let outs = node_outs(module, nid);
        match node_kind(module, nid) {
            Some(NodeKind::Prim(PrimOp::ArrayMake)) => {
                if let Some(&o) = outs.first() {
                    lens.insert(o, ins.len());
                }
            }
            Some(NodeKind::Prim(PrimOp::ArraySet)) => {
                if ins.len() == 3
                    && let Some(&o) = outs.first()
                    && let Some(l) = lookup_len(module, def_node, lens, ins[0])
                    && match_int_const(module, def_node, ins[1])
                        .and_then(|i| usize::try_from(i).ok())
                        .is_some_and(|idx| idx < l)
                {
                    lens.insert(o, l);
                }
            }
            Some(NodeKind::Gamma { branches }) => {
                let fwd = ins.get(1..).unwrap_or(&[]);
                let brs = gamma_brs(module, branches);
                for &br in brs {
                    if let Some(breg) = module.regions.get(br) {
                        for (&fv, &bp) in fwd.iter().zip(breg.params.iter()) {
                            if let Some(l) = lookup_len(module, def_node, lens, fv) {
                                lens.insert(bp, l);
                            }
                        }
                    }
                }
                stack.push(LenStep::Region { rid, idx: next_idx });
                stack.push(LenStep::FinishGamma(nid));
                for &br in brs.iter().rev() {
                    stack.push(LenStep::Region { rid: br, idx: 0 });
                }
                return;
            }
            Some(NodeKind::Theta { body }) => {
                propagate_theta_array_lens(module, def_node, body, ins, outs, lens);
                stack.push(LenStep::Region { rid, idx: next_idx });
                stack.push(LenStep::Region { rid: body, idx: 0 });
                return;
            }
            Some(kind @ NodeKind::ElseHandle { .. }) => {
                stack.push(LenStep::Region { rid, idx: next_idx });
                let mut children = Vec::new();
                push_all_child_regions(module, kind, &mut children);
                for child in children.into_iter().rev() {
                    stack.push(LenStep::Region { rid: child, idx: 0 });
                }
                return;
            }
            _ => {}
        }
    }
}

fn finish_gamma_array_lens(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    nid: NodeId,
    lens: &mut FastHashMap<ValueId, usize>,
) {
    let Some(NodeKind::Gamma { branches }) = node_kind(module, nid) else {
        return;
    };
    let brs = gamma_brs(module, branches);
    for (j, &go) in node_outs(module, nid).iter().enumerate() {
        let mut min_len: Option<usize> = None;
        for &br in brs {
            let blen = module
                .regions
                .get(br)
                .and_then(|r| r.results.get(j))
                .and_then(|&rv| lookup_len(module, def_node, lens, rv));
            match (min_len, blen) {
                (_, None) => {
                    min_len = None;
                    break;
                }
                (None, Some(l)) => min_len = Some(l),
                (Some(cur), Some(l)) => min_len = Some(cur.min(l)),
            }
        }
        if let Some(l) = min_len {
            lens.insert(go, l);
        }
    }
}

fn propagate_theta_array_lens(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    body: RegionId,
    ins: &[ValueId],
    outs: &[ValueId],
    lens: &mut FastHashMap<ValueId, usize>,
) {
    if let Some(treg) = module.regions.get(body) {
        for (i, &inp) in ins.iter().enumerate() {
            if let Some(l) = lookup_len(module, def_node, lens, inp)
                && let (Some(&p), Some(&next_v)) = (treg.params.get(i), treg.results.get(i + 1))
                && theta_slot_preserves_len(module, def_node, lens, (p, next_v, l))
            {
                lens.insert(p, l);
                if let Some(&o) = outs.get(i) {
                    lens.insert(o, l);
                }
            }
        }
    }
}

fn theta_slot_preserves_len(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    lens: &FastHashMap<ValueId, usize>,
    ctx: (ValueId, ValueId, usize),
) -> bool {
    let (param_v, next_v, need_len) = ctx;
    let mut visited: FastHashSet<ValueId> = FastHashSet::default();
    let mut work: Vec<(ValueId, Option<(RegionId, NodeId)>)> = vec![(next_v, None)];
    while let Some((raw, enclosing)) = work.pop() {
        let cur = if let Some((br, gn)) = enclosing {
            resolve_in_region(
                module,
                def_node,
                br,
                raw,
                node_ins(module, gn).get(1..).unwrap_or(&[]),
            )
        } else {
            peel_load_param(module, def_node, raw)
        };
        if cur == param_v
            || lens.get(&cur).is_some_and(|&vl| vl >= need_len)
            || !visited.insert(cur)
        {
            continue;
        }
        let Some(dn) = def_of(def_node, cur) else {
            return false;
        };
        let dins = node_ins(module, dn);
        match node_kind(module, dn) {
            Some(NodeKind::Prim(PrimOp::ArrayMake)) if dins.len() >= need_len => {}
            Some(NodeKind::Prim(PrimOp::ArraySet))
                if dins.len() == 3
                    && match_int_const(module, def_node, dins[1])
                        .and_then(|i| usize::try_from(i).ok())
                        .is_some_and(|idx| idx < need_len) =>
            {
                work.push((dins[0], enclosing));
            }
            Some(NodeKind::Gamma { branches }) => {
                let brs = gamma_brs(module, branches);
                let Some(pos) = (!brs.is_empty())
                    .then(|| node_outs(module, dn).iter().position(|&o| o == cur))
                    .flatten()
                else {
                    return false;
                };
                for &br in brs {
                    let Some(&rv) = module.regions.get(br).and_then(|r| r.results.get(pos)) else {
                        return false;
                    };
                    work.push((rv, Some((br, dn))));
                }
            }
            _ => return false,
        }
    }
    true
}
