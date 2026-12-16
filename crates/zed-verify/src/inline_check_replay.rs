//! Iterative `O(V + E + |C|)` site verification and Tarjan SCC recursion
//! checking helpers for [`crate::inline_check`].

use std::collections::HashMap;

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{ApplyTarget, NodeKind, Region, RegionId, ValueId, ZirModule, ZirType};

use crate::inline_check::{InlineCheckError, InlineSiteCert};

pub(crate) fn verify_inline_site(
    before: &ZirModule,
    after: &ZirModule,
    site: &InlineSiteCert,
    site_index: usize,
    recursive: &[bool],
    seen_calls: &mut [bool],
) -> Result<(), InlineCheckError> {
    check_site_bounds(before, after, site, site_index)?;
    let call_idx = site.call_node.index();
    if seen_calls[call_idx] {
        return Err(InlineCheckError::DuplicateCallSite {
            call_node: site.call_node,
        });
    }
    seen_calls[call_idx] = true;
    check_site_policies(before, site, recursive)?;

    let Some(call_node) = before.nodes.get(site.call_node) else {
        return Err(InlineCheckError::InvalidSiteId { site_index });
    };
    let target_ok = call_node.region == site.caller_region
        && matches!(
            call_node.kind,
            NodeKind::Apply {
                target: ApplyTarget::Direct(f)
            } if f == site.callee_func
        );
    if !target_ok {
        return Err(InlineCheckError::CallSiteTargetMismatch {
            call_node: site.call_node,
        });
    }
    let Some(callee_body_id) = before.funcs.get(site.callee_func).map(|f| f.body) else {
        return Err(InlineCheckError::InvalidSiteId { site_index });
    };
    let Some(callee_reg) = before.regions.get(callee_body_id) else {
        return Err(InlineCheckError::InvalidSiteId { site_index });
    };
    let call_inputs = before.node_inputs(site.call_node).unwrap_or(&[]);
    if call_inputs != site.arg_values.as_slice() || site.arg_values.len() != callee_reg.params.len()
    {
        return Err(InlineCheckError::ArgWiringMismatch {
            call_node: site.call_node,
        });
    }
    let (vmap, rmap) = build_site_maps(site, callee_body_id, callee_reg)?;
    verify_spliced_body(before, after, site, callee_reg, &vmap, &rmap)?;
    verify_return_and_atoms(before, after, site, callee_reg, &vmap)
}

fn check_site_bounds(
    before: &ZirModule,
    after: &ZirModule,
    site: &InlineSiteCert,
    site_index: usize,
) -> Result<(), InlineCheckError> {
    let ok = site.caller_func.index() < before.funcs.len()
        && site.callee_func.index() < before.funcs.len()
        && site.call_node.index() < before.nodes.len()
        && site.caller_region.index() < before.regions.len()
        && site
            .arg_values
            .iter()
            .all(|v| v.index() < before.values.len())
        && site
            .return_values
            .iter()
            .all(|v| v.index() < after.values.len())
        && site
            .spliced_nodes
            .iter()
            .all(|n| n.index() < after.nodes.len())
        && site
            .value_map
            .iter()
            .all(|(k, v)| k.index() < before.values.len() && v.index() < after.values.len())
        && site
            .region_map
            .iter()
            .all(|(k, v)| k.index() < before.regions.len() && v.index() < after.regions.len());
    if !ok {
        return Err(InlineCheckError::InvalidSiteId { site_index });
    }
    Ok(())
}

fn check_site_policies(
    before: &ZirModule,
    site: &InlineSiteCert,
    recursive: &[bool],
) -> Result<(), InlineCheckError> {
    if site.callee_noinline {
        return Err(InlineCheckError::NoinlineCallee {
            callee: site.callee_func,
        });
    }
    if site.caller_func == site.callee_func || recursive[site.callee_func.index()] {
        return Err(InlineCheckError::RecursiveCallee {
            callee: site.callee_func,
        });
    }
    let caller_cs = before.is_cryptosafe_func(site.caller_func);
    let callee_cs = before.is_cryptosafe_func(site.callee_func);
    if caller_cs != site.caller_cryptosafe
        || callee_cs != site.callee_cryptosafe
        || caller_cs != callee_cs
    {
        return Err(InlineCheckError::CryptosafeBoundaryViolation {
            caller: site.caller_func,
            callee: site.callee_func,
        });
    }
    let fuel_bad = match (site.caller_fuel, site.callee_fuel) {
        (None, Some(_)) => true,
        (Some(cf), Some(cal_f)) => cal_f > cf,
        _ => false,
    };
    if fuel_bad {
        return Err(InlineCheckError::FuelBoundaryViolation {
            caller: site.caller_func,
            callee: site.callee_func,
        });
    }
    Ok(())
}

type ReplayMaps = (HashMap<u32, ValueId>, HashMap<u32, RegionId>);

fn build_site_maps(
    site: &InlineSiteCert,
    callee_body_id: RegionId,
    callee_reg: &Region,
) -> Result<ReplayMaps, InlineCheckError> {
    let mut vmap = HashMap::with_capacity(site.value_map.len());
    for &(k, v) in &site.value_map {
        if vmap.insert(k.0, v).is_some() {
            return Err(InlineCheckError::UnboundSplicedValue {
                call_node: site.call_node,
                value: v,
            });
        }
    }
    for &param in &callee_reg.params {
        if !vmap.contains_key(&param.0) {
            return Err(InlineCheckError::ArgWiringMismatch {
                call_node: site.call_node,
            });
        }
    }
    let mut rmap = HashMap::with_capacity(site.region_map.len());
    for &(k, v) in &site.region_map {
        if rmap.insert(k.0, v).is_some() {
            return Err(InlineCheckError::StructuralBodyMismatch {
                call_node: site.call_node,
                callee_node: site.call_node,
            });
        }
    }
    if !rmap.contains_key(&callee_body_id.0) {
        return Err(InlineCheckError::StructuralBodyMismatch {
            call_node: site.call_node,
            callee_node: site.call_node,
        });
    }
    Ok((vmap, rmap))
}

fn verify_spliced_body(
    before: &ZirModule,
    after: &ZirModule,
    site: &InlineSiteCert,
    callee_reg: &Region,
    vmap: &HashMap<u32, ValueId>,
    rmap: &HashMap<u32, RegionId>,
) -> Result<(), InlineCheckError> {
    if site.spliced_nodes.len() != callee_reg.nodes.len() {
        return Err(InlineCheckError::StructuralBodyMismatch {
            call_node: site.call_node,
            callee_node: site.call_node,
        });
    }
    for (&cnid, &snid) in callee_reg.nodes.iter().zip(site.spliced_nodes.iter()) {
        let cnode = &before.nodes.as_slice()[cnid.index()];
        let snode = &after.nodes.as_slice()[snid.index()];
        if !node_kind_matches(before, after, cnode.kind, snode.kind, rmap) {
            return Err(InlineCheckError::StructuralBodyMismatch {
                call_node: site.call_node,
                callee_node: cnid,
            });
        }
        let cin = before.node_inputs(cnid).unwrap_or(&[]);
        let sin = after.node_inputs(snid).unwrap_or(&[]);
        if cin.len() != sin.len() {
            return Err(InlineCheckError::StructuralBodyMismatch {
                call_node: site.call_node,
                callee_node: cnid,
            });
        }
        for (&cv, &sv) in cin.iter().zip(sin.iter()) {
            match vmap.get(&cv.0) {
                Some(&expected_sv) if expected_sv == sv => {}
                _ => {
                    return Err(InlineCheckError::UnboundSplicedValue {
                        call_node: site.call_node,
                        value: sv,
                    });
                }
            }
        }
        let cout = before.node_outputs(cnid).unwrap_or(&[]);
        let sout = after.node_outputs(snid).unwrap_or(&[]);
        if cout.len() != sout.len()
            || cout
                .iter()
                .zip(sout.iter())
                .any(|(cv, sv)| vmap.get(&cv.0) != Some(sv))
        {
            return Err(InlineCheckError::StructuralBodyMismatch {
                call_node: site.call_node,
                callee_node: cnid,
            });
        }
    }
    Ok(())
}

fn node_kind_matches(
    before: &ZirModule,
    after: &ZirModule,
    ck: NodeKind,
    sk: NodeKind,
    rmap: &HashMap<u32, RegionId>,
) -> bool {
    match (ck, sk) {
        (NodeKind::Const(c1), NodeKind::Const(c2)) => before.consts.get(c1) == after.consts.get(c2),
        (
            NodeKind::Prim(_)
            | NodeKind::Apply { .. }
            | NodeKind::LoadParam { .. }
            | NodeKind::Return
            | NodeKind::PortCall { .. },
            _,
        ) => ck == sk,
        (NodeKind::Theta { body: b1 }, NodeKind::Theta { body: b2 }) => {
            rmap.get(&b1.0) == Some(&b2)
        }
        (NodeKind::Gamma { branches: b1 }, NodeKind::Gamma { branches: b2 }) => {
            let r1 = before.gamma_branches(b1).unwrap_or(&[]);
            let r2 = after.gamma_branches(b2).unwrap_or(&[]);
            r1.len() == r2.len()
                && r1
                    .iter()
                    .zip(r2.iter())
                    .all(|(x, y)| rmap.get(&x.0) == Some(y))
        }
        (
            NodeKind::ElseHandle {
                body: b1,
                arms: a1,
                default_arm: d1,
            },
            NodeKind::ElseHandle {
                body: b2,
                arms: a2,
                default_arm: d2,
            },
        ) => {
            let arms1 = before.else_arms(a1).unwrap_or(&[]);
            let arms2 = after.else_arms(a2).unwrap_or(&[]);
            rmap.get(&b1.0) == Some(&b2)
                && arms1.len() == arms2.len()
                && arms1
                    .iter()
                    .zip(arms2.iter())
                    .all(|(x, y)| x.atom == y.atom && rmap.get(&x.handler.0) == Some(&y.handler))
                && match (d1, d2) {
                    (None, None) => true,
                    (Some(x), Some(y)) => rmap.get(&x.0) == Some(&y),
                    _ => false,
                }
        }
        _ => false,
    }
}

fn verify_return_and_atoms(
    before: &ZirModule,
    after: &ZirModule,
    site: &InlineSiteCert,
    callee_reg: &Region,
    vmap: &HashMap<u32, ValueId>,
) -> Result<(), InlineCheckError> {
    if site.return_values.len() != callee_reg.results.len()
        || callee_reg
            .results
            .iter()
            .zip(site.return_values.iter())
            .any(|(cres, sres)| vmap.get(&cres.0) != Some(sres))
    {
        return Err(InlineCheckError::ReturnWiringMismatch {
            call_node: site.call_node,
        });
    }
    for &atom in &site.preserved_failure_atoms {
        let kept = site.return_values.iter().any(|&rv| {
            after
                .edge_facts
                .get(rv.index())
                .is_some_and(|ef| type_admits_specific_atom(&ef.ty, atom))
        });
        if !kept {
            return Err(InlineCheckError::FailureAtomDropped {
                call_node: site.call_node,
                atom,
            });
        }
    }
    for (&cres, &sres) in callee_reg.results.iter().zip(site.return_values.iter()) {
        if let Some(c_ef) = before.edge_facts.get(cres.index()) {
            let mut required = Vec::new();
            collect_named_atoms(&c_ef.ty, &mut required);
            let s_ef = after.edge_facts.get(sres.index());
            for atom in required {
                if !s_ef.is_some_and(|ef| type_admits_specific_atom(&ef.ty, atom)) {
                    return Err(InlineCheckError::FailureAtomDropped {
                        call_node: site.call_node,
                        atom,
                    });
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn type_admits_specific_atom(ty: &ZirType, atom: SymId) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown | ZirType::Atom(None) => return true,
            ZirType::Atom(Some(sym)) if *sym == atom => return true,
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    false
}

fn collect_named_atoms(ty: &ZirType, out: &mut Vec<SymId>) {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(Some(sym)) => out.push(*sym),
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
}

/// Strictly iterative `O(V + E)` Tarjan SCC recursion detector over `module`.
pub(crate) fn compute_recursive_func_mask(module: &ZirModule) -> Vec<bool> {
    let n = module.funcs.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut reg_stack: Vec<RegionId> = Vec::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let fi = fid.index();
        reg_stack.push(fdef.body);
        while let Some(rid) = reg_stack.pop() {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(tf),
                } = node.kind
                    && tf.index() < n
                {
                    adj[fi].push(tf.index());
                }
                push_child_regions(module, node.kind, &mut reg_stack);
            }
        }
    }
    tarjan_recursive_mask(n, &adj)
}

pub(crate) fn push_child_regions(module: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            if let Some(sl) = module.gamma_branches(branches) {
                stack.extend_from_slice(sl);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            if let Some(sl) = module.else_arms(arms) {
                for arm in sl {
                    stack.push(arm.handler);
                }
            }
            if let Some(def) = default_arm {
                stack.push(def);
            }
        }
        _ => {}
    }
}

fn tarjan_recursive_mask(n: usize, adj: &[Vec<usize>]) -> Vec<bool> {
    let mut index = vec![u32::MAX; n];
    let mut low = vec![u32::MAX; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut recursive = vec![false; n];
    let mut next_idx = 0u32;

    for start in 0..n {
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_idx;
        low[start] = next_idx;
        next_idx += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, ei)) = call_stack.last_mut() {
            let v_node = *v;
            if *ei < adj[v_node].len() {
                let w = adj[v_node][*ei];
                *ei += 1;
                if w == v_node {
                    recursive[v_node] = true;
                }
                if index[w] == u32::MAX {
                    index[w] = next_idx;
                    low[w] = next_idx;
                    next_idx += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    low[v_node] = low[v_node].min(index[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    low[parent] = low[parent].min(low[v_node]);
                }
                if low[v_node] == index[v_node] {
                    let mut scc = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        scc.push(w);
                        if w == v_node {
                            break;
                        }
                    }
                    if scc.len() > 1 {
                        for u in scc {
                            recursive[u] = true;
                        }
                    }
                }
            }
        }
    }
    recursive
}
