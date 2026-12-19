//! Closed-component analysis promoting recursive pair-tree unions (`#atom | (Self, Self)`)
//! to 1-register `ValRepr::NichedPtr(sentinel_atom_id)` backed by 24-byte `NichedPairNode`
//! slab slots (`Wave O3-A` / `P0-5`).

use zed_ds::{DenseMap, Id};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, ModuleRcPlan, NodeKind, PrimOp, RcOp, RegionId, ValueId,
    ZirModule, ZirType,
};

use crate::abi_map::ValRepr;

/// Extracts the single bare sentinel atom ID when `ty` is a closed pair-tree union
/// (`#atom | (a, b)`) classified as `CanonicalNicheKind::NichedPtr { bare_atom_count: 1 }`.
fn niched_pair_sentinel(ty: &ZirType) -> Option<u32> {
    let ZirType::Union(variants) = ty else {
        return None;
    };
    let mut has_pair = false;
    let mut sentinel: Option<u32> = None;
    for v in variants {
        match v {
            ZirType::Atom(Some(s)) if sentinel.is_none() || sentinel == Some(s.0) => {
                sentinel = Some(s.0);
            }
            ZirType::Tuple(elems) if elems.len() == 2 => has_pair = true,
            _ => return None,
        }
    }
    let s = has_pair.then_some(sentinel?)?;
    variants
        .iter()
        .all(|v| match v {
            ZirType::Tuple(elems) => elems.iter().all(|e| is_compatible_boxed_type(e, s)),
            _ => true,
        })
        .then_some(s)
}

struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        if x >= self.parent.len() {
            return x;
        }
        while self.parent[x] != x {
            let p = self.parent[x];
            self.parent[x] = self.parent[p];
            x = p;
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        if a >= self.parent.len() || b >= self.parent.len() {
            return;
        }
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[rb] = ra;
        }
    }
}

/// Promotes closed recursive pair-tree components in `val_reprs` from `BoxedWord`
/// (and their `#sentinel` constants from `UnboxedAtom`) to `ValRepr::NichedPtr(sentinel)`.
/// Returns the number of values promoted.
pub(crate) fn promote_niched_pair_components(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    enabled: bool,
    val_reprs: &mut DenseMap<ValueId, ValRepr>,
) -> usize {
    let n = module.values.len();
    if !enabled || n == 0 {
        return 0;
    }
    let mut seed_sentinel: Vec<Option<u32>> = vec![None; n];
    let mut has_any_seed = false;
    for (vid, _) in module.values.iter_enumerated() {
        if let Some(s) = module
            .edge_fact(vid)
            .and_then(|f| niched_pair_sentinel(&f.ty))
        {
            seed_sentinel[vid.index()] = Some(s);
            has_any_seed = true;
        }
    }
    if !has_any_seed {
        return 0;
    }
    let mut uf = UnionFind::new(n);
    let mut disqualified = vec![false; n];
    let func_body_region = collect_func_bodies(module);
    disqualify_special_funcs(module, rc_plan, &mut disqualified);
    link_and_audit_nodes(
        module,
        rc_plan,
        &func_body_region,
        &mut uf,
        &mut disqualified,
    );
    audit_rc_ops(module, rc_plan, &mut disqualified);
    let mut comp_sentinel: Vec<Option<u32>> = vec![None; n];
    let mut comp_bad = vec![false; n];
    for i in 0..n {
        let r = uf.find(i);
        if disqualified[i] {
            comp_bad[r] = true;
        }
        if let Some(s) = seed_sentinel[i] {
            match comp_sentinel[r] {
                None => comp_sentinel[r] = Some(s),
                Some(prev) if prev != s => comp_bad[r] = true,
                Some(_) => {}
            }
        }
    }
    for (vid, _) in module.values.iter_enumerated() {
        let r = uf.find(vid.index());
        if !comp_bad[r]
            && let Some(sentinel) = comp_sentinel[r]
            && !is_compatible_repr(val_reprs.get(vid).copied(), sentinel, module, vid)
        {
            comp_bad[r] = true;
        }
    }
    let mut promoted = 0usize;
    for (vid, _) in module.values.iter_enumerated() {
        let r = uf.find(vid.index());
        if !comp_bad[r]
            && let Some(sentinel) = comp_sentinel[r]
        {
            val_reprs.insert(vid, ValRepr::NichedPtr(sentinel));
            promoted += 1;
        }
    }
    promoted
}

fn disqualify_special_funcs(module: &ZirModule, rc_plan: &ModuleRcPlan, disqualified: &mut [bool]) {
    let rest_funcs = crate::ssa_restitute::collect_needed_restitute_funcs(module, rc_plan);
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if rest_funcs.contains(&fid)
            || module.foreign_import_of(fid).is_some()
            || module.intrinsic_of(fid).is_some()
            || module.is_memoized_func(fid)
            || module.c_exports.iter().any(|e| e.func == fid)
        {
            disqualify_region_boundary(module, fdef.body, disqualified);
        }
    }
}

fn is_compatible_boxed_type(ty: &ZirType, sentinel: u32) -> bool {
    match ty {
        ZirType::Unknown => true,
        ZirType::Atom(Some(s)) => s.0 == sentinel,
        ZirType::Tuple(elems) => {
            elems.len() == 2 && elems.iter().all(|e| is_compatible_boxed_type(e, sentinel))
        }
        ZirType::Union(variants) => {
            !variants.is_empty()
                && variants
                    .iter()
                    .all(|v| is_compatible_boxed_type(v, sentinel))
        }
        _ => false,
    }
}

fn is_compatible_repr(
    repr: Option<ValRepr>,
    sentinel: u32,
    module: &ZirModule,
    vid: ValueId,
) -> bool {
    match repr {
        Some(ValRepr::BoxedWord) => module
            .edge_fact(vid)
            .is_none_or(|f| is_compatible_boxed_type(&f.ty, sentinel)),
        Some(ValRepr::UnboxedAtom) => module
            .edge_fact(vid)
            .is_some_and(|f| f.ty == ZirType::Atom(Some(zed_intern::SymId(sentinel)))),
        _ => false,
    }
}

fn collect_func_bodies(module: &ZirModule) -> Vec<Option<FuncId>> {
    let mut map = vec![None; module.regions.len()];
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if let Some(slot) = map.get_mut(fdef.body.index()) {
            *slot = Some(fid);
        }
    }
    map
}

fn disqualify_region_boundary(module: &ZirModule, rid: RegionId, disqualified: &mut [bool]) {
    if let Some(reg) = module.regions.get(rid) {
        mark_all(&reg.params, disqualified);
        mark_all(&reg.results, disqualified);
    }
}

fn link_and_audit_nodes(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    func_body: &[Option<FuncId>],
    uf: &mut UnionFind,
    disqualified: &mut [bool],
) {
    let _ = func_body;
    for (nid, node) in module.nodes.iter_enumerated() {
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let outputs = module.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::Const(cid) => {
                if let Some(ConstVal::Atom(_)) = module.const_val(cid) {
                    // Bare atom constant may belong to a NichedPtr component if flowing into it.
                } else {
                    mark_all(outputs, disqualified);
                }
            }
            NodeKind::Prim(PrimOp::TupleMake) if inputs.len() == 2 && outputs.len() == 1 => {
                uf.union(inputs[0].index(), outputs[0].index());
                uf.union(inputs[1].index(), outputs[0].index());
            }
            NodeKind::Prim(PrimOp::TupleGet(idx))
                if idx <= 1 && inputs.len() == 1 && outputs.len() == 1 =>
            {
                let has_take = rc_plan.node(nid).is_some_and(|n| {
                    n.pre
                        .iter()
                        .any(|op| matches!(op, RcOp::DismantleTake { .. }))
                });
                if has_take {
                    mark_all(inputs, disqualified);
                    mark_all(outputs, disqualified);
                } else {
                    uf.union(inputs[0].index(), outputs[0].index());
                }
            }
            NodeKind::Prim(PrimOp::AtomIs(_) | PrimOp::IsAnyAtom) => {
                mark_all(outputs, disqualified);
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee_fid),
            } => {
                link_direct_apply(module, callee_fid, inputs, outputs, uf, disqualified);
            }
            NodeKind::Gamma { branches } => {
                link_gamma(
                    module,
                    module.gamma_branches(branches).unwrap_or(&[]),
                    inputs,
                    outputs,
                    uf,
                    disqualified,
                );
            }
            NodeKind::Theta { body } => {
                link_theta(module, body, inputs, outputs, uf, disqualified);
            }
            _ => {
                mark_all(inputs, disqualified);
                mark_all(outputs, disqualified);
                disqualify_subregions(module, node.kind, disqualified);
            }
        }
    }
}

fn link_direct_apply(
    module: &ZirModule,
    callee_fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    uf: &mut UnionFind,
    disqualified: &mut [bool],
) {
    let Some(reg) = module
        .funcs
        .get(callee_fid)
        .and_then(|f| module.regions.get(f.body))
    else {
        mark_all(inputs, disqualified);
        mark_all(outputs, disqualified);
        return;
    };
    if reg.params.len() != inputs.len() || reg.results.len() != outputs.len() {
        mark_all(inputs, disqualified);
        mark_all(outputs, disqualified);
        return;
    }
    for (&arg, &param) in inputs.iter().zip(&reg.params) {
        uf.union(arg.index(), param.index());
    }
    for (&out, &res) in outputs.iter().zip(&reg.results) {
        uf.union(out.index(), res.index());
    }
}

fn link_gamma(
    module: &ZirModule,
    branches: &[RegionId],
    inputs: &[ValueId],
    outputs: &[ValueId],
    uf: &mut UnionFind,
    disqualified: &mut [bool],
) {
    if branches.len() != 2
        && let Some(&pred) = inputs.first()
        && let Some(slot) = disqualified.get_mut(pred.index())
    {
        *slot = true;
    }
    let forwarded = inputs.get(1..).unwrap_or(&[]);
    for &br in branches {
        let Some(reg) = module.regions.get(br) else {
            mark_all(forwarded, disqualified);
            mark_all(outputs, disqualified);
            continue;
        };
        if reg.params.len() != forwarded.len() || reg.results.len() != outputs.len() {
            mark_all(forwarded, disqualified);
            mark_all(outputs, disqualified);
            continue;
        }
        for (&inp, &param) in forwarded.iter().zip(&reg.params) {
            uf.union(inp.index(), param.index());
        }
        for (&out, &res) in outputs.iter().zip(&reg.results) {
            uf.union(out.index(), res.index());
        }
    }
}

fn link_theta(
    module: &ZirModule,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    uf: &mut UnionFind,
    disqualified: &mut [bool],
) {
    let reg = match module.regions.get(body) {
        Some(reg)
            if reg.params.len() == inputs.len()
                && reg.results.len() == inputs.len() + 1
                && outputs.len() == inputs.len() =>
        {
            reg
        }
        _ => {
            mark_all(inputs, disqualified);
            mark_all(outputs, disqualified);
            disqualify_region_boundary(module, body, disqualified);
            return;
        }
    };
    if let Some(&cond) = reg.results.first()
        && let Some(slot) = disqualified.get_mut(cond.index())
    {
        *slot = true;
    }
    for i in 0..inputs.len() {
        let p = reg.params[i].index();
        uf.union(inputs[i].index(), p);
        uf.union(p, reg.results[i + 1].index());
        uf.union(p, outputs[i].index());
    }
}

fn disqualify_subregions(module: &ZirModule, kind: NodeKind, disqualified: &mut [bool]) {
    match kind {
        NodeKind::Lambda { body, .. } => {
            disqualify_region_boundary(module, body, disqualified);
        }
        NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                disqualify_region_boundary(module, br, disqualified);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            disqualify_region_boundary(module, body, disqualified);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                disqualify_region_boundary(module, arm.handler, disqualified);
            }
            if let Some(def_rid) = default_arm {
                disqualify_region_boundary(module, def_rid, disqualified);
            }
        }
        _ => {}
    }
}

fn audit_rc_ops(module: &ZirModule, rc_plan: &ModuleRcPlan, disqualified: &mut [bool]) {
    let check_op = |op: &RcOp, disqualified: &mut [bool]| match *op {
        RcOp::DropResidual { agg, .. } | RcOp::DismantleTake { agg, .. } => {
            if let Some(slot) = disqualified.get_mut(agg.index()) {
                *slot = true;
            }
        }
        RcOp::Restitute { value, .. } => {
            if let Some(slot) = disqualified.get_mut(value.index()) {
                *slot = true;
            }
        }
        RcOp::Dup(_) | RcOp::Drop(_) | RcOp::TryReuse { .. } => {}
    };
    for (rid, _) in module.regions.iter_enumerated() {
        if let Some(rplan) = rc_plan.region(rid) {
            for op in &rplan.entry_ops {
                check_op(op, disqualified);
            }
            for op in &rplan.exit_ops {
                check_op(op, disqualified);
            }
        }
    }
    for (nid, _) in module.nodes.iter_enumerated() {
        if let Some(nplan) = rc_plan.node(nid) {
            for op in &nplan.pre {
                check_op(op, disqualified);
            }
            for op in &nplan.post {
                check_op(op, disqualified);
            }
        }
    }
}

fn mark_all(vids: &[ValueId], disqualified: &mut [bool]) {
    for &v in vids {
        if let Some(slot) = disqualified.get_mut(v.index()) {
            *slot = true;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn niche_pair_edge_guards() {
        let leaf = ZirType::Atom(Some(zed_intern::SymId(7)));
        assert_eq!(niched_pair_sentinel(&ZirType::Union(vec![leaf])), None);
        let (mut uf, mut m, mut dq) = (UnionFind::new(5), ZirModule::new(), vec![false; 5]);
        let v = ValueId::from_u32;
        assert_eq!(uf.find(9), 9);
        uf.union(9, 0);
        link_theta(
            &m,
            RegionId::from_u32(0),
            &[v(0)],
            &[v(0)],
            &mut uf,
            &mut dq,
        );
        assert!(dq[0]);
        let rid = m.regions.push(zed_zir::Region {
            kind: zed_zir::RegionKind::Function,
            params: vec![v(1)],
            nodes: Vec::new(),
            results: vec![v(2), v(3)],
        });
        link_theta(&m, rid, &[v(0)], &[v(4)], &mut uf, &mut dq);
        assert!(dq[2] && uf.find(0) == uf.find(4));
        let lam = NodeKind::Lambda {
            body: rid,
            param_count: 0,
            result_count: 0,
        };
        disqualify_subregions(&m, lam, &mut dq);
        assert!(dq[1] && dq[3]);
    }
}
