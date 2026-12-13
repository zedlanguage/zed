//! Independent `O(V + E)` `@cryptosafe` region and `#secret` taint derivation
//! for [`super::verify_par_fork_module_with_policy`] (`design/05-05 §3.5`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule};

use super::ParForkVerifyPolicy;

/// Independently derives `@cryptosafe` regions and `#secret`-tainted values
/// directly from ZIR structural markers and caller policy, never trusting a
/// self-reported `ParForkPlan::cryptosafe == false` flag.
pub(super) struct DerivedCryptosafe {
    cryptosafe_regions: FastHashSet<RegionId>,
    secret_values: FastHashSet<ValueId>,
}

impl DerivedCryptosafe {
    pub(super) fn compute(module: &ZirModule, policy: &ParForkVerifyPolicy) -> Self {
        let mut cryptosafe_regions = policy.cryptosafe_regions.clone();
        let mut secret_values = policy.secret_values.clone();
        let mut seeded_funcs: FastHashSet<FuncId> = policy.cryptosafe_funcs.clone();
        seeded_funcs.extend(module.cryptosafe_funcs.iter().copied());
        let region_owner = map_regions_to_funcs(module);

        seed_structural_cryptosafe(
            module,
            &region_owner,
            &mut cryptosafe_regions,
            &mut seeded_funcs,
            &mut secret_values,
        );
        propagate_cryptosafe_calls(
            module,
            &region_owner,
            &cryptosafe_regions,
            &mut seeded_funcs,
        );
        for (&rid, &fid) in &region_owner {
            if seeded_funcs.contains(&fid) {
                cryptosafe_regions.insert(rid);
            }
        }
        propagate_secret_values_linear(module, &mut secret_values);
        Self {
            cryptosafe_regions,
            secret_values,
        }
    }

    pub(super) fn node_is_cryptosafe(
        &self,
        module: &ZirModule,
        nid: NodeId,
        sub_regions: &[RegionId],
    ) -> bool {
        if let Some(node) = module.nodes.get(nid)
            && self.cryptosafe_regions.contains(&node.region)
        {
            return true;
        }
        if module
            .node_inputs(nid)
            .unwrap_or(&[])
            .iter()
            .any(|v| self.secret_values.contains(v))
        {
            return true;
        }
        if module
            .node_outputs(nid)
            .unwrap_or(&[])
            .iter()
            .any(|v| self.secret_values.contains(v))
        {
            return true;
        }
        sub_regions.iter().any(|r| {
            self.cryptosafe_regions.contains(r)
                || region_touches_secret(module, *r, &self.secret_values)
        })
    }
}

fn seed_structural_cryptosafe(
    module: &ZirModule,
    region_owner: &FastHashMap<RegionId, FuncId>,
    cryptosafe_regions: &mut FastHashSet<RegionId>,
    seeded_funcs: &mut FastHashSet<FuncId>,
    secret_values: &mut FastHashSet<ValueId>,
) {
    for (nid, node) in module.nodes.iter_enumerated() {
        if matches!(
            node.kind,
            NodeKind::ParBool {
                full_scan: true,
                ..
            }
        ) {
            cryptosafe_regions.insert(node.region);
            seeded_funcs.extend(region_owner.get(&node.region).copied());
            for &ov in module.node_outputs(nid).unwrap_or(&[]) {
                secret_values.insert(ov);
            }
        }
    }
    for plan in &module.par_fork_plans {
        if plan.cryptosafe
            && let Some(n) = module.nodes.get(plan.node)
            && let Some(&fid) = region_owner.get(&n.region)
        {
            seeded_funcs.insert(fid);
        }
    }
    let has_cs_theta = module
        .theta_plans
        .iter()
        .any(|p| p.key_only_split.cryptosafe_padded_bound.is_some());
    if has_cs_theta {
        let mut found_theta = false;
        for (_, node) in module.nodes.iter_enumerated() {
            if matches!(node.kind, NodeKind::Theta { .. }) {
                found_theta = true;
                cryptosafe_regions.insert(node.region);
                seeded_funcs.extend(region_owner.get(&node.region).copied());
            }
        }
        if !found_theta {
            seeded_funcs.extend(region_owner.values().copied());
        }
    }
}

fn propagate_cryptosafe_calls(
    module: &ZirModule,
    owner: &FastHashMap<RegionId, FuncId>,
    regions: &FastHashSet<RegionId>,
    funcs: &mut FastHashSet<FuncId>,
) {
    if funcs.is_empty() && regions.is_empty() {
        return;
    }
    let mut callees: FastHashMap<FuncId, Vec<FuncId>> = FastHashMap::default();
    for (_, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } = node.kind
        {
            if regions.contains(&node.region) {
                funcs.insert(callee);
            }
            if let Some(&caller) = owner.get(&node.region) {
                callees.entry(caller).or_default().push(callee);
            }
        }
    }
    let mut work: Vec<_> = funcs.iter().copied().collect();
    while let Some(caller) = work.pop() {
        for &callee in callees.get(&caller).into_iter().flatten() {
            if funcs.insert(callee) {
                work.push(callee);
            }
        }
    }
}

fn map_regions_to_funcs(module: &ZirModule) -> FastHashMap<RegionId, FuncId> {
    let mut owner = FastHashMap::default();
    let mut stack = Vec::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        stack.push(fdef.body);
        while let Some(rid) = stack.pop() {
            if owner.insert(rid, fid).is_some() {
                continue;
            }
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = module.nodes.get(nid) {
                        push_child_regions(module, node.kind, &mut stack);
                    }
                }
            }
        }
    }
    owner
}

pub(super) fn push_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[])),
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            out.extend(default_arm);
        }
        _ => {}
    }
}

#[inline]
fn push_checked(edges: &mut Vec<(usize, usize)>, u: usize, v: usize, limit: usize) {
    if u < limit && v < limit {
        edges.push((u, v));
    }
}

fn propagate_secret_values_linear(module: &ZirModule, secrets: &mut FastHashSet<ValueId>) {
    if secrets.is_empty() {
        return;
    }
    let num_vals = module.values.len();
    let total = num_vals + module.nodes.len();
    let mut edges: Vec<(usize, usize)> = Vec::with_capacity(num_vals * 2);
    let mut child_buf = Vec::new();
    for (nid, node) in module.nodes.iter_enumerated() {
        let nv = num_vals + nid.index();
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            push_checked(&mut edges, inp.index(), nv, total);
        }
        for &out in module.node_outputs(nid).unwrap_or(&[]) {
            push_checked(&mut edges, nv, out.index(), total);
        }
        match node.kind {
            NodeKind::LoadParam { index } => {
                if let Some(param) = module
                    .regions
                    .get(node.region)
                    .and_then(|r| r.params.get(index as usize))
                {
                    push_checked(&mut edges, param.index(), nv, total);
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => {
                if let Some(body) = module
                    .funcs
                    .get(fid)
                    .and_then(|f| module.regions.get(f.body))
                {
                    for (arg, param) in module
                        .node_inputs(nid)
                        .unwrap_or(&[])
                        .iter()
                        .zip(&body.params)
                    {
                        push_checked(&mut edges, arg.index(), param.index(), total);
                    }
                    for (result, out) in body
                        .results
                        .iter()
                        .zip(module.node_outputs(nid).unwrap_or(&[]))
                    {
                        push_checked(&mut edges, result.index(), out.index(), total);
                    }
                }
            }
            _ => {}
        }
        child_buf.clear();
        push_child_regions(module, node.kind, &mut child_buf);
        for &crid in &child_buf {
            if let Some(reg) = module.regions.get(crid) {
                for &inner_nid in &reg.nodes {
                    push_checked(&mut edges, nv, num_vals + inner_nid.index(), total);
                }
                for &pv in &reg.params {
                    push_checked(&mut edges, nv, pv.index(), total);
                }
                for &rv in &reg.results {
                    push_checked(&mut edges, rv.index(), nv, total);
                }
            }
        }
    }
    mark_reachable(secrets, num_vals, total, &edges);
}

fn mark_reachable(
    secrets: &mut FastHashSet<ValueId>,
    num_vals: usize,
    total: usize,
    edges: &[(usize, usize)],
) {
    let mut out_deg = vec![0usize; total];
    for &(u, _) in edges {
        out_deg[u] += 1;
    }
    let mut offsets = Vec::with_capacity(total + 1);
    let mut acc = 0usize;
    offsets.push(0);
    for &d in &out_deg {
        acc += d;
        offsets.push(acc);
    }
    let mut cursor = offsets[..total].to_vec();
    let mut succs = vec![0usize; acc];
    for &(u, v) in edges {
        succs[cursor[u]] = v;
        cursor[u] += 1;
    }
    let mut tainted = vec![false; total];
    let mut queue = Vec::with_capacity(secrets.len());
    for &sv in secrets.iter() {
        if sv.index() < num_vals && !tainted[sv.index()] {
            tainted[sv.index()] = true;
            queue.push(sv.index());
        }
    }
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        for &v in &succs[offsets[u]..offsets[u + 1]] {
            if !tainted[v] {
                tainted[v] = true;
                queue.push(v);
            }
        }
    }
    for (raw, &is_tainted) in tainted.iter().enumerate().take(num_vals) {
        if is_tainted {
            secrets.insert(ValueId(u32::try_from(raw).unwrap_or(u32::MAX)));
        }
    }
}

fn region_touches_secret(
    module: &ZirModule,
    root: RegionId,
    secrets: &FastHashSet<ValueId>,
) -> bool {
    if secrets.is_empty() {
        return false;
    }
    let mut stack = vec![root];
    let mut seen = FastHashSet::default();
    while let Some(rid) = stack.pop() {
        if !seen.insert(rid) {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if reg.params.iter().any(|v| secrets.contains(v))
            || reg.results.iter().any(|v| secrets.contains(v))
        {
            return true;
        }
        for &nid in &reg.nodes {
            let in_sec = module
                .node_inputs(nid)
                .unwrap_or(&[])
                .iter()
                .any(|v| secrets.contains(v));
            let out_sec = module
                .node_outputs(nid)
                .unwrap_or(&[])
                .iter()
                .any(|v| secrets.contains(v));
            if in_sec || out_sec {
                return true;
            }
            if let Some(node) = module.nodes.get(nid) {
                push_child_regions(module, node.kind, &mut stack);
            }
        }
    }
    false
}
