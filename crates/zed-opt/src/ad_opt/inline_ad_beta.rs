//! Eligibility analysis and pure bounded `Lambda` beta-reduction helpers for
//! [`super::inline_ad_callees`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, Purity, RegionId, ValueId, ValueOrigin, ZirModule,
};

const AD_SYNTH_SYM_LO: u32 = 0x7000_0000;
const AD_SYNTH_SYM_HI: u32 = 0x7FFF_FFFF;
const MAX_INLINE_AD_NODES: usize = 128;

pub(super) struct LambdaDef {
    pub(super) body: RegionId,
    pub(super) param_count: u32,
    pub(super) result_count: u32,
    pub(super) mapped_captures: Vec<ValueId>,
}

pub(super) fn collect_eligible_ad_callees(
    src: &ZirModule,
    crypto_regs: &[bool],
    crypto_set: &FastHashSet<FuncId>,
) -> FastHashSet<FuncId> {
    let mut out = FastHashSet::default();
    for (fid, fdef) in src.funcs.iter_enumerated() {
        if !is_ad_candidate(src, fid)
            || crypto_set.contains(&fid)
            || crypto_regs.get(fdef.body.index()).copied().unwrap_or(false)
        {
            continue;
        }
        if is_pure_bounded_region(src, fdef.body, crypto_set) && !is_recursive(src, fid) {
            out.insert(fid);
        }
    }
    out
}

fn is_ad_candidate(src: &ZirModule, fid: FuncId) -> bool {
    src.ad_sites.iter().any(|s| s.lowered && s.func == fid)
        || (AD_SYNTH_SYM_LO..=AD_SYNTH_SYM_HI).contains(&src.funcs.as_slice()[fid.index()].name.0)
}

pub(super) fn is_pure_bounded_region(
    src: &ZirModule,
    root: RegionId,
    crypto_set: &FastHashSet<FuncId>,
) -> bool {
    let mut stack = vec![root];
    let mut total_nodes = 0usize;
    while let Some(rid) = stack.pop() {
        let reg = &src.regions.as_slice()[rid.index()];
        total_nodes += reg.nodes.len();
        if total_nodes > MAX_INLINE_AD_NODES {
            return false;
        }
        for &nid in &reg.nodes {
            let pure = src
                .node_outputs(nid)
                .unwrap_or(&[])
                .iter()
                .all(|&v| src.edge_fact(v).is_some_and(|f| f.purity == Purity::Pure));
            if !pure {
                return false;
            }
            match src.nodes.as_slice()[nid.index()].kind {
                NodeKind::Const(_) | NodeKind::Prim(_) => {}
                NodeKind::Apply {
                    target: ApplyTarget::Direct(sub),
                } if !crypto_set.contains(&sub) => {}
                NodeKind::Gamma { branches } => {
                    stack.extend(src.gamma_branches(branches).unwrap_or(&[]).iter().copied());
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                _ => return false,
            }
        }
    }
    true
}

fn is_recursive(src: &ZirModule, root: FuncId) -> bool {
    let mut visited = FastHashSet::default();
    let mut fstack = vec![root];
    while let Some(fid) = fstack.pop() {
        let mut rstack = vec![src.funcs.as_slice()[fid.index()].body];
        while let Some(rid) = rstack.pop() {
            for &nid in &src.regions.as_slice()[rid.index()].nodes {
                match src.nodes.as_slice()[nid.index()].kind {
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(sub),
                    } => {
                        if sub == root {
                            return true;
                        }
                        if visited.insert(sub) {
                            fstack.push(sub);
                        }
                    }
                    NodeKind::Gamma { branches } => {
                        rstack.extend(src.gamma_branches(branches).unwrap_or(&[]).iter().copied());
                    }
                    NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => rstack.push(body),
                    _ => {}
                }
            }
        }
    }
    false
}

pub(super) fn has_eligible_call_site(
    src: &ZirModule,
    eligible: &FastHashSet<FuncId>,
    crypto_regs: &[bool],
    crypto_set: &FastHashSet<FuncId>,
) -> bool {
    src.regions.iter_enumerated().any(|(rid, reg)| {
        !crypto_regs.get(rid.index()).copied().unwrap_or(false)
            && reg
                .nodes
                .iter()
                .any(|&nid| match src.nodes.as_slice()[nid.index()].kind {
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(c),
                    } => eligible.contains(&c) && can_inline_call_arity(src, nid, c),
                    NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    } => can_beta_reduce_indirect_site(src, rid, nid, crypto_regs, crypto_set),
                    _ => false,
                })
    })
}

pub(super) fn can_inline_call_arity(src: &ZirModule, call_nid: NodeId, callee: FuncId) -> bool {
    let cbody = &src.regions.as_slice()[src.funcs.as_slice()[callee.index()].body.index()];
    let ins = src.node_inputs(call_nid).unwrap_or(&[]);
    let outs = src.node_outputs(call_nid).unwrap_or(&[]);
    ins.len() == cbody.params.len() && outs.len() == cbody.results.len()
}

fn can_beta_reduce_indirect_site(
    src: &ZirModule,
    rid: RegionId,
    call_nid: NodeId,
    crypto_regs: &[bool],
    crypto_set: &FastHashSet<FuncId>,
) -> bool {
    let ins = src.node_inputs(call_nid).unwrap_or(&[]);
    let outs = src.node_outputs(call_nid).unwrap_or(&[]);
    let Some(&callee_val) = ins.first() else {
        return false;
    };
    let Some(vdef) = src.values.get(callee_val) else {
        return false;
    };
    if vdef.region != rid {
        return false;
    }
    let ValueOrigin::NodeOutput {
        node: lam_nid,
        index: 0,
    } = vdef.origin
    else {
        return false;
    };
    let NodeKind::Lambda {
        body,
        param_count,
        result_count,
    } = src.nodes.as_slice()[lam_nid.index()].kind
    else {
        return false;
    };
    if crypto_regs.get(body.index()).copied().unwrap_or(false) {
        return false;
    }
    let cap_count = src.node_inputs(lam_nid).map_or(0, <[ValueId]>::len);
    let breg = &src.regions.as_slice()[body.index()];
    ins.len() == 1 + param_count as usize
        && outs.len() == result_count as usize
        && breg.params.len() == param_count as usize + cap_count
        && breg.results.len() == result_count as usize
        && is_pure_bounded_region(src, body, crypto_set)
}
