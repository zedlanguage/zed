//! Strictly `O(V + E)` lock-step RVSDG region isomorphism engine with inline
//! `ValueKeyPath`, `NodeRemapInfo`, and outer-origin compatibility checks.

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_zir::{
    AliasClass, EdgeFact, KeyStep, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::index::{gamma_brs, node_ins, node_outs};

struct IsoState<'a> {
    b: &'a ZirModule,
    a: &'a ZirModule,
    b_remaps: &'a [Option<usize>],
    a_remaps: &'a [Option<usize>],
    b_kps: &'a [Option<usize>],
    a_kps: &'a [Option<usize>],
    allow_outer: bool,
    rmap: FxHashMap<RegionId, RegionId>,
    vmap: FxHashMap<ValueId, ValueId>,
    outer_map: FxHashMap<ValueId, ValueId>,
    outer_rev: FxHashMap<ValueId, ValueId>,
    queue: Vec<(RegionId, RegionId)>,
}

impl IsoState<'_> {
    fn val_matches(&mut self, bv: ValueId, av: ValueId) -> bool {
        if let Some(&mapped) = self.vmap.get(&bv) {
            return mapped == av;
        }
        if !self.allow_outer {
            return false;
        }
        if let Some(&mapped) = self.outer_map.get(&bv) {
            return mapped == av;
        }
        if self.outer_rev.contains_key(&av)
            || !facts_iso(self.b.edge_fact(bv), self.a.edge_fact(av), &self.rmap)
            || !outer_origin_compat(self.b, self.a, bv, av)
        {
            return false;
        }
        self.outer_map.insert(bv, av);
        self.outer_rev.insert(av, bv);
        true
    }

    fn keypaths_iso(&mut self, bv: ValueId, av: ValueId) -> bool {
        let bk = self.b_kps.get(bv.index()).copied().flatten();
        let ak = self.a_kps.get(av.index()).copied().flatten();
        match (bk, ak) {
            (None, None) => true,
            (Some(bi), Some(ai)) => {
                let (bkp, akp) = (&self.b.keypaths[bi], &self.a.keypaths[ai]);
                let src_ok = match (bkp.source, akp.source) {
                    (None, None) => true,
                    (Some(bs), Some(asrc)) => self.val_matches(bs, asrc),
                    _ => false,
                };
                let (b_steps, a_steps) = (bkp.keypath.as_slice(), akp.keypath.as_slice());
                src_ok
                    && bkp.transform == akp.transform
                    && bkp.origin == akp.origin
                    && b_steps.len() == a_steps.len()
                    && b_steps
                        .iter()
                        .zip(a_steps.iter())
                        .all(|(bs, as_)| match (bs, as_) {
                            (KeyStep::DynamicKey(bv2), KeyStep::DynamicKey(av2)) => {
                                self.val_matches(*bv2, *av2)
                            }
                            _ => bs == as_,
                        })
            }
            _ => false,
        }
    }

    fn check_node(&mut self, bn: NodeId, an: NodeId) -> bool {
        let (Some(b_node), Some(a_node)) = (self.b.nodes.get(bn), self.a.nodes.get(an)) else {
            return false;
        };
        if !kinds_iso(
            self.b,
            self.a,
            b_node.kind,
            a_node.kind,
            &mut self.rmap,
            &mut self.queue,
        ) {
            return false;
        }
        let (b_ins, a_ins) = (node_ins(self.b, bn), node_ins(self.a, an));
        if b_ins.len() != a_ins.len()
            || !b_ins
                .iter()
                .zip(a_ins.iter())
                .all(|(&bv, &av)| self.val_matches(bv, av))
        {
            return false;
        }
        let (b_outs, a_outs) = (node_outs(self.b, bn), node_outs(self.a, an));
        if b_outs.len() != a_outs.len() {
            return false;
        }
        for (&bv, &av) in b_outs.iter().zip(a_outs.iter()) {
            if !facts_iso(self.b.edge_fact(bv), self.a.edge_fact(av), &self.rmap)
                || !self.keypaths_iso(bv, av)
            {
                return false;
            }
            self.vmap.insert(bv, av);
        }
        let br_idx = self.b_remaps.get(bn.index()).copied().flatten();
        let ar_idx = self.a_remaps.get(an.index()).copied().flatten();
        match (br_idx, ar_idx) {
            (None, None) => true,
            (Some(bi), Some(ai)) => {
                let (bm, am) = (&self.b.remaps[bi], &self.a.remaps[ai]);
                bm.op == am.op
                    && bm.lineage == am.lineage
                    && bm.empty_level_policy == am.empty_level_policy
                    && bm.may_collide == am.may_collide
                    && bm.cert.as_ref().map(|c| c.digest) == am.cert.as_ref().map(|c| c.digest)
            }
            _ => false,
        }
    }
}

/// Checks lock-step structural isomorphism of two regions in `O(min(|r1|, |r2|))`
/// time, using FIFO region traversal so dominating values are mapped before use.
#[expect(
    clippy::too_many_arguments,
    reason = "lock-step region isomorphism threads both modules, pre-indexed metadata, and outer mode"
)]
pub(crate) fn regions_isomorphic(
    b: &ZirModule,
    a: &ZirModule,
    b_root: RegionId,
    a_root: RegionId,
    b_remaps: &[Option<usize>],
    a_remaps: &[Option<usize>],
    b_kps: &[Option<usize>],
    a_kps: &[Option<usize>],
    allow_outer: bool,
) -> bool {
    let mut st = IsoState {
        b,
        a,
        b_remaps,
        a_remaps,
        b_kps,
        a_kps,
        allow_outer,
        rmap: FxHashMap::default(),
        vmap: FxHashMap::default(),
        outer_map: FxHashMap::default(),
        outer_rev: FxHashMap::default(),
        queue: vec![(b_root, a_root)],
    };
    st.rmap.insert(b_root, a_root);
    let mut head = 0usize;
    while head < st.queue.len() {
        let (br_id, ar_id) = st.queue[head];
        head += 1;
        let (Some(br), Some(ar)) = (b.regions.get(br_id), a.regions.get(ar_id)) else {
            return false;
        };
        if br.kind != ar.kind
            || br.params.len() != ar.params.len()
            || br.nodes.len() != ar.nodes.len()
            || br.results.len() != ar.results.len()
        {
            return false;
        }
        for (&bp, &ap) in br.params.iter().zip(ar.params.iter()) {
            if !facts_iso(b.edge_fact(bp), a.edge_fact(ap), &st.rmap) || !st.keypaths_iso(bp, ap) {
                return false;
            }
            st.vmap.insert(bp, ap);
        }
        for (&bn, &an) in br.nodes.iter().zip(ar.nodes.iter()) {
            if !st.check_node(bn, an) {
                return false;
            }
        }
        if !br
            .results
            .iter()
            .zip(ar.results.iter())
            .all(|(&bv, &av)| st.val_matches(bv, av))
        {
            return false;
        }
    }
    true
}

/// `O(1)` shallow origin compatibility check for outer free-variable references
/// (distinguishing e.g. `param 0` `xs` vs `param 1` `ys`, and `ArrayLen(xs)` vs `ArrayLen(ys)`).
fn outer_origin_compat(b: &ZirModule, a: &ZirModule, bv: ValueId, av: ValueId) -> bool {
    let (Some(bo), Some(ao)) = (
        b.values.get(bv).map(|v| v.origin),
        a.values.get(av).map(|v| v.origin),
    ) else {
        return false;
    };
    match (bo, ao) {
        (
            ValueOrigin::RegionParam { index: bi, .. },
            ValueOrigin::RegionParam { index: ai, .. },
        ) => bi == ai,
        (
            ValueOrigin::NodeOutput {
                node: bn,
                index: bi,
            },
            ValueOrigin::NodeOutput {
                node: an,
                index: ai,
            },
        ) if bi == ai => {
            let (Some(bk), Some(ak)) = (
                b.nodes.get(bn).map(|n| n.kind),
                a.nodes.get(an).map(|n| n.kind),
            ) else {
                return false;
            };
            match (bk, ak) {
                (NodeKind::Prim(bp), NodeKind::Prim(ap)) => {
                    bp == ap
                        && node_ins(b, bn).len() == node_ins(a, an).len()
                        && node_ins(b, bn).iter().zip(node_ins(a, an).iter()).all(
                            |(&bi_v, &ai_v)| match (
                                b.values.get(bi_v).map(|v| v.origin),
                                a.values.get(ai_v).map(|v| v.origin),
                            ) {
                                (
                                    Some(ValueOrigin::RegionParam { index: x, .. }),
                                    Some(ValueOrigin::RegionParam { index: y, .. }),
                                ) => x == y,
                                _ => true,
                            },
                        )
                }
                _ => std::mem::discriminant(&bk) == std::mem::discriminant(&ak),
            }
        }
        _ => false,
    }
}

fn kinds_iso(
    b: &ZirModule,
    a: &ZirModule,
    bk: NodeKind,
    ak: NodeKind,
    rmap: &mut FxHashMap<RegionId, RegionId>,
    queue: &mut Vec<(RegionId, RegionId)>,
) -> bool {
    match (bk, ak) {
        (NodeKind::Const(bc), NodeKind::Const(ac)) => b.const_val(bc) == a.const_val(ac),
        (NodeKind::Prim(bp), NodeKind::Prim(ap)) => bp == ap,
        (NodeKind::Return, NodeKind::Return) => true,
        (NodeKind::LoadParam { index: bi }, NodeKind::LoadParam { index: ai }) => bi == ai,
        (NodeKind::Apply { target: bt }, NodeKind::Apply { target: at }) => bt == at,
        (NodeKind::PortCall { port: bp, op: bo }, NodeKind::PortCall { port: ap, op: ao }) => {
            bp == ap && bo == ao
        }
        (
            NodeKind::Lambda {
                body: bb,
                param_count: bp,
                result_count: br,
            },
            NodeKind::Lambda {
                body: ab,
                param_count: ap,
                result_count: ar,
            },
        ) => {
            if bp != ap || br != ar {
                return false;
            }
            rmap.insert(bb, ab);
            queue.push((bb, ab));
            true
        }
        (NodeKind::Theta { body: bb }, NodeKind::Theta { body: ab }) => {
            rmap.insert(bb, ab);
            queue.push((bb, ab));
            true
        }
        (NodeKind::Gamma { branches: bb }, NodeKind::Gamma { branches: ab }) => {
            let (b_brs, a_brs) = (gamma_brs(b, bb), gamma_brs(a, ab));
            if b_brs.len() != a_brs.len() {
                return false;
            }
            for (&b_r, &a_r) in b_brs.iter().zip(a_brs.iter()) {
                rmap.insert(b_r, a_r);
                queue.push((b_r, a_r));
            }
            true
        }
        (
            NodeKind::ElseHandle {
                body: bb,
                arms: ba,
                default_arm: bd,
            },
            NodeKind::ElseHandle {
                body: ab,
                arms: aa,
                default_arm: ad,
            },
        ) => else_handles_iso(b, a, bb, ba, bd, ab, aa, ad, rmap, queue),
        _ => false,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "ElseHandle comparison pairs bodies, arms, and optional default handlers across two modules"
)]
fn else_handles_iso(
    b: &ZirModule,
    a: &ZirModule,
    bb: RegionId,
    ba: zed_zir::IdSpan,
    bd: Option<RegionId>,
    ab: RegionId,
    aa: zed_zir::IdSpan,
    ad: Option<RegionId>,
    rmap: &mut FxHashMap<RegionId, RegionId>,
    queue: &mut Vec<(RegionId, RegionId)>,
) -> bool {
    let (b_arms, a_arms) = (
        b.else_arms(ba).unwrap_or(&[]),
        a.else_arms(aa).unwrap_or(&[]),
    );
    if b_arms.len() != a_arms.len() {
        return false;
    }
    rmap.insert(bb, ab);
    queue.push((bb, ab));
    for (bx, ax) in b_arms.iter().zip(a_arms.iter()) {
        if bx.atom != ax.atom {
            return false;
        }
        rmap.insert(bx.handler, ax.handler);
        queue.push((bx.handler, ax.handler));
    }
    match (bd, ad) {
        (Some(br), Some(ar)) => {
            rmap.insert(br, ar);
            queue.push((br, ar));
            true
        }
        (None, None) => true,
        _ => false,
    }
}

fn facts_iso(
    bf: Option<&EdgeFact>,
    af: Option<&EdgeFact>,
    rmap: &FxHashMap<RegionId, RegionId>,
) -> bool {
    let (Some(bf), Some(af)) = (bf, af) else {
        return bf.is_none() && af.is_none();
    };
    let alias_ok = match (bf.alias, af.alias) {
        (AliasClass::Region(br), AliasClass::Region(ar)) => rmap.get(&br).copied() == Some(ar),
        (x, y) => x == y,
    };
    alias_ok
        && bf.ty == af.ty
        && bf.purity == af.purity
        && bf.domain == af.domain
        && bf.cost == af.cost
        && bf.fact_addr == af.fact_addr
}
