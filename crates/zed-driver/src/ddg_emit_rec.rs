#![forbid(unsafe_code)]

//! Callee-first verified [`TerminationCert`] selection and call-graph recursive
//! SCC detection for [`crate::ddg_emit`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_stage::RecEffectsTable;
use zed_verify::TerminationCert;
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ZirModule};

/// Collects callee-first verified [`TerminationCert`]s covering every recursive
/// SCC in `module` (plus transitive external callees) and maps each certified
/// recursive `FuncId` to its `scc_id`.
pub(crate) fn collect_verified_rec_certs(
    module: &ZirModule,
    rec_effects: &RecEffectsTable,
    interner: &Interner,
) -> (Vec<TerminationCert>, FastHashMap<FuncId, u32>) {
    let rec_fids = find_recursive_funcs(module);
    if rec_fids.is_empty() || rec_effects.sccs.is_empty() {
        return (Vec::new(), FastHashMap::default());
    }
    let unique_by_name = index_unique_funcs_by_name(module, interner);
    let mut needed: FastHashSet<&str> = FastHashSet::default();
    for &fid in &rec_fids {
        if let Some(func) = module.funcs.get(fid)
            && let Some(name) = interner.resolve(func.name)
        {
            needed.insert(name);
        }
    }
    let include = mark_needed_sccs(rec_effects, &unique_by_name, &mut needed);
    let mut certs = Vec::new();
    let mut rec_func_scc: FastHashMap<FuncId, u32> =
        FastHashMap::with_capacity_and_hasher(rec_fids.len(), Default::default());
    for (idx, scc) in rec_effects.sccs.iter().enumerate() {
        if include[idx]
            && let Some(tc) = &scc.cert
        {
            for m in &tc.scc.members {
                if let Some((fid, _)) = unique_by_name.get(m.name.as_str()).copied().flatten()
                    && rec_fids.contains(&fid)
                {
                    rec_func_scc.insert(fid, tc.scc.scc_id);
                }
            }
            certs.push(tc.clone());
        }
    }
    (certs, rec_func_scc)
}

fn index_unique_funcs_by_name<'a>(
    module: &ZirModule,
    interner: &'a Interner,
) -> FastHashMap<&'a str, Option<(FuncId, usize)>> {
    let mut map: FastHashMap<&'a str, Option<(FuncId, usize)>> = FastHashMap::default();
    for (fid, func) in module.funcs.iter_enumerated() {
        if let Some(name) = interner.resolve(func.name) {
            let arity = module.regions.get(func.body).map_or(0, |r| r.params.len());
            map.entry(name)
                .and_modify(|slot| *slot = None)
                .or_insert(Some((fid, arity)));
        }
    }
    map
}

fn mark_needed_sccs<'a>(
    rec_effects: &'a RecEffectsTable,
    unique_by_name: &FastHashMap<&'a str, Option<(FuncId, usize)>>,
    needed: &mut FastHashSet<&'a str>,
) -> Vec<bool> {
    let mut include = vec![false; rec_effects.sccs.len()];
    for (idx, scc) in rec_effects.sccs.iter().enumerate().rev() {
        let (Some(_), Some(tc)) = (&scc.report, &scc.cert) else {
            continue;
        };
        if !tc
            .scc
            .members
            .iter()
            .any(|m| needed.contains(m.name.as_str()))
        {
            continue;
        }
        let all_match = tc.scc.members.iter().all(|m| {
            matches!(
                unique_by_name.get(m.name.as_str()).copied().flatten(),
                Some((_, arity)) if arity == m.param_count as usize
            )
        });
        if all_match {
            include[idx] = true;
            for m in &tc.scc.members {
                for ext in &m.external_callees {
                    needed.insert(ext.name.as_str());
                }
            }
        }
    }
    include
}

fn find_recursive_funcs(module: &ZirModule) -> FastHashSet<FuncId> {
    let n = module.funcs.len();
    if n == 0 {
        return FastHashSet::default();
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self = vec![false; n];
    let mut work: Vec<RegionId> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let src = fid.0 as usize;
        scan_func_calls(
            module,
            src,
            func.body,
            n,
            &mut work,
            &mut adj[src],
            &mut has_self,
        );
    }
    tarjan_recursive_funcs(&adj, &has_self)
}

fn tarjan_recursive_funcs(adj: &[Vec<usize>], has_self: &[bool]) -> FastHashSet<FuncId> {
    let n = adj.len();
    let mut index_of = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut dfs_stack: Vec<(usize, usize)> = Vec::new();
    let mut next_idx: u32 = 0;
    let mut rec = FastHashSet::default();
    for start in 0..n {
        if index_of[start] != u32::MAX {
            continue;
        }
        index_of[start] = next_idx;
        low[start] = next_idx;
        next_idx += 1;
        on_stack[start] = true;
        tarjan_stack.push(start);
        dfs_stack.push((start, 0));
        while let Some((u, edge_i)) = dfs_stack.last_mut() {
            let u = *u;
            if *edge_i < adj[u].len() {
                let v = adj[u][*edge_i];
                *edge_i += 1;
                if index_of[v] == u32::MAX {
                    index_of[v] = next_idx;
                    low[v] = next_idx;
                    next_idx += 1;
                    on_stack[v] = true;
                    tarjan_stack.push(v);
                    dfs_stack.push((v, 0));
                } else if on_stack[v] {
                    low[u] = low[u].min(index_of[v]);
                }
            } else {
                dfs_stack.pop();
                if let Some(&(parent, _)) = dfs_stack.last() {
                    low[parent] = low[parent].min(low[u]);
                }
                if low[u] == index_of[u] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == u {
                            break;
                        }
                    }
                    if comp.len() > 1 || (comp.len() == 1 && has_self[comp[0]]) {
                        for w in comp {
                            if let Ok(raw) = u32::try_from(w) {
                                rec.insert(FuncId(raw));
                            }
                        }
                    }
                }
            }
        }
    }
    rec
}

fn scan_func_calls(
    module: &ZirModule,
    src: usize,
    root: RegionId,
    func_count: usize,
    work: &mut Vec<RegionId>,
    out_edges: &mut Vec<usize>,
    has_self: &mut [bool],
) {
    work.clear();
    work.push(root);
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if (callee.0 as usize) < func_count => {
                    let dst = callee.0 as usize;
                    out_edges.push(dst);
                    if dst == src {
                        has_self[src] = true;
                    }
                }
                NodeKind::Gamma { branches } => {
                    if let Some(brs) = module.gamma_branches(branches) {
                        work.extend_from_slice(brs);
                    }
                }
                NodeKind::ParBool { branches, .. } => {
                    if let Some(brs) = module.par_bool_branches(branches) {
                        work.extend_from_slice(brs);
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => work.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    work.push(body);
                    if let Some(arm_slice) = module.else_arms(arms) {
                        for arm in arm_slice {
                            work.push(arm.handler);
                        }
                    }
                    if let Some(def_r) = default_arm {
                        work.push(def_r);
                    }
                }
                _ => {}
            }
        }
    }
}
