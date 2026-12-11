//! Strictly iterative `O(V + E)` RVSDG function-subgraph extractor & splicer
//! for AD and symbolic lowering (`R6-02b`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::ad_splice_kind::{copy_mapped_pool, map_spliced_kind};
use crate::error::ZirError;
use crate::facts::AliasClass;
use crate::ir::{
    ApplyTarget, ConstId, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind, Region, RegionId,
    ValueDef, ValueId, ValueOrigin, ZirModule,
};
use crate::linalg_ad_meta::ad_helper_sym_seed;
use crate::tree_shake::{TreeShakeRoots, tree_shake_module};

#[derive(Default)]
pub(crate) struct SpliceMaps {
    pub(crate) funcs: FastHashMap<FuncId, FuncId>,
    pub(crate) regions: FastHashMap<RegionId, RegionId>,
    pub(crate) nodes: FastHashMap<NodeId, NodeId>,
    pub(crate) values: FastHashMap<ValueId, ValueId>,
    pub(crate) consts: FastHashMap<ConstId, ConstId>,
}

enum CopyMode<'a> {
    Extract {
        export: FuncId,
    },
    Splice {
        src_root: FuncId,
        dst_fid: FuncId,
        next_helper_sym: &'a mut u32,
    },
}

/// Splices `src_root` and its transitive helpers from `src` into `dst_fid`, then compacts `dst`.
pub fn splice_func_from_module(
    dst: &mut ZirModule,
    dst_fid: FuncId,
    src: &ZirModule,
    src_root: FuncId,
) -> Result<(), ZirError> {
    splice_func_from_module_with_externs(dst, dst_fid, src, src_root, &[])
}

/// Splices `src_root` into `dst_fid` with external redirects, then compacts `dst`.
pub fn splice_func_from_module_with_externs(
    dst: &mut ZirModule,
    dst_fid: FuncId,
    src: &ZirModule,
    src_root: FuncId,
    extern_funcs: &[(FuncId, FuncId)],
) -> Result<(), ZirError> {
    splice_func_no_compact(dst, dst_fid, src, src_root, extern_funcs)?;
    compact_module_funcs(dst)
}

/// Compacts orphaned regions/nodes/values once after batch splicing, preserving all [`FuncId`]s.
pub fn compact_module_funcs(dst: &mut ZirModule) -> Result<(), ZirError> {
    let all_roots: Vec<FuncId> = (0..dst.funcs.len())
        .map(|i| FuncId::from_u32(u32_idx(i)))
        .collect();
    let (compacted, _) = tree_shake_module(dst, &TreeShakeRoots::Explicit(all_roots))?;
    *dst = compacted;
    Ok(())
}

/// Extracts `root` (plus `extra_roots` if referenced) into a minimal [`ZirModule`] in `O(|subgraph|)`.
pub fn extract_func_subgraph(
    src: &ZirModule,
    root: FuncId,
    extra_roots: &[FuncId],
) -> Result<(ZirModule, FuncId), ZirError> {
    check_func_in_bounds(src, root)?;
    let empty_ext = FastHashMap::default();
    let (mut lf, mut lr) = collect_src_subgraph(src, &[root], &empty_ext)?;
    if !extra_roots.is_empty() && lf.iter().any(|f| extra_roots.contains(f)) {
        let mut seeds = Vec::with_capacity(extra_roots.len() + 1);
        seeds.push(root);
        seeds.extend_from_slice(extra_roots);
        (lf, lr) = collect_src_subgraph(src, &seeds, &empty_ext)?;
    }
    let (mut out, mut maps) = (ZirModule::new(), SpliceMaps::default());
    copy_live_subgraph_into(
        src,
        &mut out,
        (&lf, &lr),
        CopyMode::Extract { export: root },
        &mut maps,
    )?;
    let out_root = maps.funcs[&root];
    out.entry = Some(out_root);
    Ok((out, out_root))
}

/// Splices `src_root` from `src` into `dst_fid` in `dst` without compacting `dst`
/// (`O(|subgraph|)` per call; pair with a single [`compact_module_funcs`] after a batch).
pub fn splice_func_no_compact(
    dst: &mut ZirModule,
    dst_fid: FuncId,
    src: &ZirModule,
    src_root: FuncId,
    extern_funcs: &[(FuncId, FuncId)],
) -> Result<(), ZirError> {
    let mut seed = ad_helper_sym_seed(dst);
    splice_func_no_compact_seeded(dst, dst_fid, src, src_root, extern_funcs, &mut seed)
}

/// Like [`splice_func_no_compact`], reusing a caller-owned helper-symbol cursor
/// (`O(1)` per spliced helper across batches) so spliced private helpers never
/// collide with top-level user or prelude symbols in `dst`.
pub fn splice_func_no_compact_seeded(
    dst: &mut ZirModule,
    dst_fid: FuncId,
    src: &ZirModule,
    src_root: FuncId,
    extern_funcs: &[(FuncId, FuncId)],
    next_helper_sym: &mut u32,
) -> Result<(), ZirError> {
    check_func_in_bounds(dst, dst_fid)?;
    check_func_in_bounds(src, src_root)?;
    let mut maps = SpliceMaps {
        funcs: extern_funcs.iter().copied().collect(),
        ..SpliceMaps::default()
    };
    let (lf, lr) = collect_src_subgraph(src, &[src_root], &maps.funcs)?;
    let mode = CopyMode::Splice {
        src_root,
        dst_fid,
        next_helper_sym,
    };
    copy_live_subgraph_into(src, dst, (&lf, &lr), mode, &mut maps)
}

pub(crate) fn u32_idx(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

fn check_func_in_bounds(m: &ZirModule, fid: FuncId) -> Result<(), ZirError> {
    m.funcs
        .get(fid)
        .map(|_| ())
        .ok_or(ZirError::FuncOutOfBounds {
            func: fid,
            count: m.funcs.len(),
        })
}

pub(crate) fn reg_oob(region: RegionId, count: usize) -> ZirError {
    ZirError::RegionOutOfBounds { region, count }
}

fn pool_oob(pool: &'static str, span: IdSpan, pool_len: usize) -> ZirError {
    ZirError::PoolRangeOutOfBounds {
        pool,
        start: span.start,
        len: span.len,
        pool_len,
    }
}

fn copy_live_subgraph_into(
    src: &ZirModule,
    dst: &mut ZirModule,
    (live_funcs, live_regions): (&[FuncId], &[RegionId]),
    mut mode: CopyMode<'_>,
    maps: &mut SpliceMaps,
) -> Result<(), ZirError> {
    if let CopyMode::Splice {
        src_root, dst_fid, ..
    } = &mode
    {
        maps.funcs.insert(*src_root, *dst_fid);
    }
    for &sfid in live_funcs {
        let Some(fdef) = src.funcs.get(sfid).copied() else {
            continue;
        };
        let (name, exported) = match &mut mode {
            CopyMode::Extract { export } => (fdef.name, *export == sfid),
            CopyMode::Splice { src_root, .. } if *src_root == sfid => continue,
            CopyMode::Splice {
                next_helper_sym, ..
            } => {
                let sym = SymId(**next_helper_sym);
                **next_helper_sym = next_helper_sym.saturating_add(1);
                (sym, false)
            }
        };
        let nf = dst.funcs.push(FuncDef {
            name,
            body: RegionId(0),
            exported,
            span: fdef.span,
        });
        maps.funcs.insert(sfid, nf);
    }
    prealloc_entities(src, dst, live_regions, maps)?;
    populate_entities(src, dst, live_regions, maps)?;
    for &sfid in live_funcs {
        if let Some(sb) = src.funcs.get(sfid).map(|f| f.body)
            && let Some(fd) = dst.funcs.get_mut(maps.funcs[&sfid])
        {
            fd.body = maps.regions[&sb];
        }
    }
    Ok(())
}

fn collect_src_subgraph(
    src: &ZirModule,
    seeds: &[FuncId],
    extern_map: &FastHashMap<FuncId, FuncId>,
) -> Result<(Vec<FuncId>, Vec<RegionId>), ZirError> {
    let mut seen_funcs: FastHashSet<FuncId> = FastHashSet::default();
    let mut seen_regions: FastHashSet<RegionId> = FastHashSet::default();
    let mut func_queue: Vec<FuncId> = seeds
        .iter()
        .copied()
        .filter(|&f| seen_funcs.insert(f))
        .collect();
    let (mut live_funcs, mut live_regions, mut reg_stack) = (Vec::new(), Vec::new(), Vec::new());

    while let Some(fid) = func_queue.pop() {
        check_func_in_bounds(src, fid)?;
        live_funcs.push(fid);
        reg_stack.push(src.funcs.get(fid).map_or(RegionId(0), |f| f.body));
        while let Some(rid) = reg_stack.pop() {
            let reg = src
                .regions
                .get(rid)
                .ok_or_else(|| reg_oob(rid, src.regions.len()))?;
            if !seen_regions.insert(rid) {
                continue;
            }
            live_regions.push(rid);
            for &nid in &reg.nodes {
                let node = src.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
                    node: nid,
                    count: src.nodes.len(),
                })?;
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
                    && !extern_map.contains_key(&callee)
                    && seen_funcs.insert(callee)
                {
                    func_queue.push(callee);
                }
                push_src_child_regions(src, node.kind, &mut reg_stack)?;
            }
        }
    }
    live_funcs.sort_unstable();
    live_regions.sort_unstable();
    Ok((live_funcs, live_regions))
}

fn push_src_child_regions(
    src: &ZirModule,
    kind: NodeKind,
    stack: &mut Vec<RegionId>,
) -> Result<(), ZirError> {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            let slice = src
                .gamma_branches(branches)
                .ok_or_else(|| pool_oob("region_pool", branches, src.region_pool.len()))?;
            stack.extend_from_slice(slice);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            let arm_slice = src
                .else_arms(arms)
                .ok_or_else(|| pool_oob("else_arm_pool", arms, src.else_arm_pool.len()))?;
            stack.extend(arm_slice.iter().map(|a| a.handler));
            if let Some(def) = default_arm {
                stack.push(def);
            }
        }
        _ => {}
    }
    Ok(())
}

fn prealloc_entities(
    src: &ZirModule,
    dst: &mut ZirModule,
    live_regions: &[RegionId],
    maps: &mut SpliceMaps,
) -> Result<(), ZirError> {
    for &srid in live_regions {
        let sreg = src
            .regions
            .get(srid)
            .ok_or_else(|| reg_oob(srid, src.regions.len()))?;
        let drid = dst.regions.push(Region {
            kind: sreg.kind,
            params: Vec::with_capacity(sreg.params.len()),
            nodes: Vec::with_capacity(sreg.nodes.len()),
            results: Vec::with_capacity(sreg.results.len()),
        });
        maps.regions.insert(srid, drid);
        for (idx, &svid) in sreg.params.iter().enumerate() {
            let origin = ValueOrigin::RegionParam {
                region: drid,
                index: u32_idx(idx),
            };
            push_mapped_value(src, dst, (drid, svid, origin), &mut maps.values)?;
        }
        for &snid in &sreg.nodes {
            let dnid = dst.nodes.push(Node {
                region: drid,
                kind: NodeKind::Return,
                inputs: IdSpan::new(0, 0),
                outputs: IdSpan::new(0, 0),
            });
            dst.node_spans.push(src.node_spans[snid.index()]);
            maps.nodes.insert(snid, dnid);
            for (slot, &svid) in src.node_outputs(snid).unwrap_or(&[]).iter().enumerate() {
                let origin = ValueOrigin::NodeOutput {
                    node: dnid,
                    index: u32_idx(slot),
                };
                push_mapped_value(src, dst, (drid, svid, origin), &mut maps.values)?;
            }
        }
    }
    Ok(())
}

fn push_mapped_value(
    src: &ZirModule,
    dst: &mut ZirModule,
    (drid, svid, origin): (RegionId, ValueId, ValueOrigin),
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> Result<(), ZirError> {
    let sdef = src
        .values
        .get(svid)
        .ok_or_else(|| val_oob(svid, src.values.len()))?;
    let dvid = dst.values.push(ValueDef {
        region: drid,
        origin,
        name: sdef.name,
    });
    dst.edge_facts.push(src.edge_facts[svid.index()].clone());
    vmap.insert(svid, dvid);
    Ok(())
}

fn val_oob(value: ValueId, count: usize) -> ZirError {
    ZirError::ValueOutOfBounds { value, count }
}

fn populate_entities(
    src: &ZirModule,
    dst: &mut ZirModule,
    live_regions: &[RegionId],
    maps: &mut SpliceMaps,
) -> Result<(), ZirError> {
    for &dvid in maps.values.values() {
        if let Some(fact) = dst.edge_facts.get_mut(dvid.index())
            && let AliasClass::Region(old_r) = fact.alias
        {
            fact.alias = maps
                .regions
                .get(&old_r)
                .copied()
                .map_or(AliasClass::Unknown, AliasClass::Region);
        }
    }
    for &srid in live_regions {
        let Some(sreg) = src.regions.get(srid) else {
            continue;
        };
        if let Some(dreg) = dst.regions.get_mut(maps.regions[&srid]) {
            dreg.params = sreg.params.iter().map(|v| maps.values[v]).collect();
            dreg.nodes = sreg.nodes.iter().map(|n| maps.nodes[n]).collect();
            dreg.results = sreg.results.iter().map(|v| maps.values[v]).collect();
        }
        for &snid in &sreg.nodes {
            let Some(snode) = src.nodes.get(snid).copied() else {
                continue;
            };
            let ins = copy_mapped_pool(
                src.node_inputs(snid).unwrap_or(&[]),
                &maps.values,
                &mut dst.value_pool,
                val_oob,
            )?;
            let outs = copy_mapped_pool(
                src.node_outputs(snid).unwrap_or(&[]),
                &maps.values,
                &mut dst.value_pool,
                val_oob,
            )?;
            let dkind = map_spliced_kind(src, snode.kind, maps, dst)?;
            if let Some(dnode) = dst.nodes.get_mut(maps.nodes[&snid]) {
                (dnode.kind, dnode.inputs, dnode.outputs) = (dkind, ins, outs);
            }
        }
    }
    Ok(())
}
