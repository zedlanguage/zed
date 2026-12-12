//! ZIR call-graph shortest-path reachability chains and runtime-helper
//! retention attribution backing [`crate::agent_size`].

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use zed_intern::Interner;
use zed_zir::{ApplyTarget, ConstVal, FuncId, NodeKind, PrimOp, ZirModule};

use crate::agent_mem::collect_func_regions_iter;

const MAX_VERBATIM_HOPS: usize = 6;

#[derive(Clone, Copy)]
struct HopMeta {
    root: FuncId,
    root_kind: &'static str,
    first_hop: Option<FuncId>,
    parent: Option<FuncId>,
    depth: usize,
}

/// Computes shortest BFS reachability chains from `entry` (plus explicit C
/// exports), then any remaining unvisited exported library roots, to every
/// reachable [`FuncId`] in `module` in `O(V + E)` time and `O(V)` output size
/// (middle-eliding chains deeper than 6 hops).
pub(crate) fn compute_zir_retention_chains(
    module: &ZirModule,
    interner: &Interner,
) -> BTreeMap<FuncId, String> {
    let adj = build_direct_call_graph(module);
    let mut meta: BTreeMap<FuncId, HopMeta> = BTreeMap::new();
    let mut queue: VecDeque<(FuncId, HopMeta)> = VecDeque::new();
    if let Some(entry) = module.entry {
        seed_root(&mut meta, &mut queue, entry, "entry");
    }
    for exp in &module.c_exports {
        seed_root(&mut meta, &mut queue, exp.func, "export");
    }
    drain_bfs(&adj, &mut meta, &mut queue);
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if fdef.exported && !meta.contains_key(&fid) {
            seed_root(&mut meta, &mut queue, fid, "export");
        }
    }
    drain_bfs(&adj, &mut meta, &mut queue);
    let mut chains = BTreeMap::new();
    for (&fid, &hop) in &meta {
        chains.insert(fid, format_hop_chain(fid, hop, &meta, module, interner));
    }
    chains
}

fn seed_root(
    meta: &mut BTreeMap<FuncId, HopMeta>,
    queue: &mut VecDeque<(FuncId, HopMeta)>,
    fid: FuncId,
    root_kind: &'static str,
) {
    if let Entry::Vacant(slot) = meta.entry(fid) {
        let root_meta = HopMeta {
            root: fid,
            root_kind,
            first_hop: None,
            parent: None,
            depth: 0,
        };
        slot.insert(root_meta);
        queue.push_back((fid, root_meta));
    }
}

fn drain_bfs(
    adj: &BTreeMap<FuncId, BTreeSet<FuncId>>,
    meta: &mut BTreeMap<FuncId, HopMeta>,
    queue: &mut VecDeque<(FuncId, HopMeta)>,
) {
    while let Some((cur, cur_meta)) = queue.pop_front() {
        for &callee in adj.get(&cur).into_iter().flatten() {
            if let Entry::Vacant(slot) = meta.entry(callee) {
                let first_hop = if cur_meta.depth == 0 {
                    Some(callee)
                } else {
                    cur_meta.first_hop
                };
                let next_meta = HopMeta {
                    root: cur_meta.root,
                    root_kind: cur_meta.root_kind,
                    first_hop,
                    parent: Some(cur),
                    depth: cur_meta.depth + 1,
                };
                slot.insert(next_meta);
                queue.push_back((callee, next_meta));
            }
        }
    }
}

fn build_direct_call_graph(module: &ZirModule) -> BTreeMap<FuncId, BTreeSet<FuncId>> {
    let mut patch_by_region: BTreeMap<zed_zir::RegionId, Vec<FuncId>> = BTreeMap::new();
    for spec in module
        .patch_plans
        .iter()
        .filter_map(|p| p.dynamic_delta.as_ref())
        .chain(
            module
                .splice_plans
                .iter()
                .filter_map(|p| p.inner.dynamic_delta.as_ref()),
        )
    {
        if let Some(callee) = spec.update_lambda
            && let Some(def) = module.values.get(spec.delta_src)
        {
            patch_by_region.entry(def.region).or_default().push(callee);
        }
    }
    let mut adj: BTreeMap<FuncId, BTreeSet<FuncId>> = BTreeMap::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let mut callees = BTreeSet::new();
        for rid in collect_func_regions_iter(module, fdef.body) {
            if let Some(extra) = patch_by_region.get(&rid) {
                callees.extend(extra.iter().copied());
            }
            for node in module
                .regions
                .get(rid)
                .into_iter()
                .flat_map(|r| r.nodes.iter().copied())
                .filter_map(|nid| module.nodes.get(nid))
            {
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
                {
                    callees.insert(callee);
                }
            }
        }
        adj.insert(fid, callees);
    }
    adj
}

fn format_hop_chain(
    fid: FuncId,
    hop: HopMeta,
    meta: &BTreeMap<FuncId, HopMeta>,
    module: &ZirModule,
    interner: &Interner,
) -> String {
    let root_name = func_display(module, interner, hop.root);
    if hop.depth == 0 {
        return format!("{} `{root_name}`", hop.root_kind);
    }
    if hop.depth <= MAX_VERBATIM_HOPS {
        let mut path = Vec::with_capacity(hop.depth + 1);
        let mut cur = fid;
        for _ in 0..=MAX_VERBATIM_HOPS {
            path.push(cur);
            match meta.get(&cur).and_then(|m| m.parent) {
                Some(p) => cur = p,
                None => break,
            }
        }
        path.reverse();
        let mut out = format!("{} `{root_name}`", hop.root_kind);
        for &node in path.iter().skip(1) {
            out.push_str(" -> ");
            out.push_str(&func_display(module, interner, node));
        }
        return out;
    }
    let first_id = hop.first_hop.unwrap_or(hop.root);
    let par_id = hop.parent.unwrap_or(hop.root);
    let elided = hop.depth.saturating_sub(2);
    format!(
        "{} `{root_name}` -> {} -> ... (+{elided} hops) -> {} -> {}",
        hop.root_kind,
        func_display(module, interner, first_id),
        func_display(module, interner, par_id),
        func_display(module, interner, fid),
    )
}

/// Maps imported `zed_rt_*` / `zed_jit_*` runtime helper symbols to the
/// shortest ZIR caller chain invoking a primitive that requires them.
pub(crate) fn infer_runtime_helper_reasons(
    module: &ZirModule,
    interner: &Interner,
    chains: &BTreeMap<FuncId, String>,
) -> BTreeMap<String, String> {
    let mut reasons = BTreeMap::new();
    reasons.insert(
        "zed_aot_run".to_owned(),
        "main (AOT shim) -> runtime entry harness `zed_aot_run`".to_owned(),
    );
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let chain = chains
            .get(&fid)
            .cloned()
            .unwrap_or_else(|| func_display(module, interner, fid));
        for rid in collect_func_regions_iter(module, fdef.body) {
            for node in module
                .regions
                .get(rid)
                .into_iter()
                .flat_map(|r| r.nodes.iter().copied())
                .filter_map(|nid| module.nodes.get(nid))
            {
                match node.kind {
                    NodeKind::Prim(op) => {
                        if let Some(helper) = prim_runtime_family(op) {
                            reasons
                                .entry(helper.to_owned())
                                .or_insert_with(|| format!("{chain} -> {op:?}"));
                        }
                    }
                    NodeKind::Const(cid) => match module.const_val(cid) {
                        Some(ConstVal::Rat(_)) => {
                            reasons
                                .entry("zed_jit_const_rat".to_owned())
                                .or_insert_with(|| format!("{chain} -> exact rat constant"));
                        }
                        Some(ConstVal::Int(v)) if v.to_i64().is_none() => {
                            reasons
                                .entry("zed_jit_const_bigint".to_owned())
                                .or_insert_with(|| format!("{chain} -> arbitrary-precision int"));
                        }
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
    }
    reasons
}

const fn prim_runtime_family(op: PrimOp) -> Option<&'static str> {
    use PrimOp::{
        ArrayConcat, ArrayGet, ArrayLen, ArrayMake, ArrayPop, ArrayPush, ArraySet, ArraySlice,
        BytesConcat, BytesMake, BytesSlice, Div, MapGet, MapImage, MapInverse, MapKeys, MapMake,
        MapRemove, MapSet, MapValues, Mod, RecordGet, RecordMake, RecordWith, SetDiff, SetInsert,
        SetInter, SetMake, SetRemove, SetUnion,
    };
    match op {
        ArrayMake | ArrayPush | ArrayPop | ArraySet | ArrayConcat => {
            Some("zed_jit_array_new_owned")
        }
        ArrayGet => Some("zed_jit_array_get_owned"),
        ArraySlice => Some("zed_jit_array_slice_owned"),
        ArrayLen => Some("zed_jit_len"),
        RecordMake | RecordGet(_) => Some("zed_jit_record_make_owned"),
        RecordWith(_) => Some("zed_jit_record_with_owned"),
        Div => Some("zed_jit_i64_div_euclid"),
        Mod => Some("zed_jit_i64_rem_pos"),
        MapMake | MapGet | MapSet | MapRemove | MapKeys | MapValues | MapInverse | MapImage => {
            Some("zed_jit_map_new_owned")
        }
        SetMake | SetInsert | SetRemove | SetUnion | SetInter | SetDiff => {
            Some("zed_jit_set_new_owned")
        }
        BytesMake | BytesSlice | BytesConcat => Some("zed_jit_const_bytes"),
        _ => None,
    }
}

fn func_display(module: &ZirModule, interner: &Interner, fid: FuncId) -> String {
    match module.funcs.get(fid) {
        Some(f) => interner.resolve_or_empty(f.name).to_owned(),
        None => format!("f{}", fid.0),
    }
}
