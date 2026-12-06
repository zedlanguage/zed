//! Deterministic topological [`SpecDedupTable`] and [`DedupPlan`] assembly
//! from settled per-SCC [`CanonicalSpecHash`] values.

#![forbid(unsafe_code)]

use zed_check::effects::FactSummary;
use zed_ds::{Id, NodeId as DsNodeId};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule};

use crate::eval_cache::hash_const_val;
use crate::residual_topo::{ModuleTopoDeps, topo_order_region_nodes_with_deps};
use crate::spec_dedup::{
    CanonicalSpecHash, CanonicalSpecId, SpecDedupEntry, SpecDedupInput, SpecDedupTable,
    fold::CandidateOutput,
    hash::{CandRole, DedupPlan},
};

const DF_TAGS: [u8; 7] = [0x7A, 0x7B, 0x7C, 0x7D, 0x7E, 0x7F, 0x80];

pub(crate) fn assemble_dedup_plan(
    input: &SpecDedupInput<'_>,
    cand: &CandidateOutput,
    roles: &[CandRole],
    components: &[Vec<DsNodeId>],
    canon_hashes: &[CanonicalSpecHash],
    fact_digests: &[Digest],
) -> DedupPlan {
    let mut plan = DedupPlan {
        table: SpecDedupTable {
            clone_to_canonical: vec![CanonicalSpecId::Shared(0); input.spec.specs.len()],
            ..SpecDedupTable::default()
        },
        shared_reps: Vec::new(),
        cand_to_final_fid: (0..cand.module.funcs.len())
            .map(|i| FuncId(u32::try_from(i).unwrap_or(u32::MAX)))
            .collect(),
        dead_params_eliminated: 0,
    };
    let mut base_hash_by_def = FastHashMap::default();
    seed_base_entries(
        input,
        cand,
        canon_hashes,
        fact_digests,
        &mut plan.table,
        &mut base_hash_by_def,
    );

    for comp in components {
        let mut comp_clones: Vec<(DefId, usize, FuncId)> = comp
            .iter()
            .filter_map(|&u| match roles[u.index()] {
                CandRole::Clone(ci) => Some((input.spec.specs[ci].def, ci, FuncId(u.0))),
                CandRole::Base(_) => None,
            })
            .collect();
        comp_clones.sort_unstable_by_key(|&(def, ci, _)| (def.0, ci));
        for (_, ci, cfid) in comp_clones {
            register_clone(
                input,
                cand,
                ci,
                cfid,
                canon_hashes[cfid.index()],
                fact_digests[cfid.index()],
                &base_hash_by_def,
                &mut plan,
            );
        }
    }

    for (ci, outcome) in input.spec.specs.iter().enumerate() {
        if cand.clone_cand_fids[ci].is_none() {
            let cid = CanonicalSpecId::Base(outcome.def);
            plan.table.clone_to_canonical[ci] = cid;
            plan.table.key_to_canonical.insert(outcome.key, cid);
        }
    }
    plan
}

fn seed_base_entries(
    input: &SpecDedupInput<'_>,
    cand: &CandidateOutput,
    canon_hashes: &[CanonicalSpecHash],
    fact_digests: &[Digest],
    table: &mut SpecDedupTable,
    base_hash_by_def: &mut FastHashMap<DefId, (CanonicalSpecHash, FuncId)>,
) {
    let mut base_defs: Vec<(DefId, FuncId)> = input.func_ids.iter().map(|(d, &f)| (d, f)).collect();
    base_defs.sort_unstable_by_key(|&(d, _)| d.0);
    for (def, base_fid) in base_defs {
        let Some(&cand_fid) = cand.base_cand_fids.get(base_fid.index()) else {
            continue;
        };
        let (m, idx) = (&cand.module, cand_fid.index());
        let arity = m
            .funcs
            .get(cand_fid)
            .and_then(|f| m.regions.get(f.body))
            .map_or(0, |r| r.params.len());
        let (hash, fact_digest) = (canon_hashes[idx], fact_digests[idx]);
        let facts = input
            .spec
            .fn_facts(def)
            .cloned()
            .unwrap_or_else(FactSummary::empty);
        base_hash_by_def.insert(def, (hash, base_fid));
        table.base_entries.insert(
            def,
            SpecDedupEntry {
                id: CanonicalSpecId::Base(def),
                hash,
                fact_digest,
                source_def: def,
                zir_func: Some(base_fid),
                surviving_params: (0..arity).collect(),
                effects: input.spec.fn_effects(def),
                facts,
                is_cryptosafe: cand.decl_meta.cryptosafe_defs.contains(&def),
                is_sanitizer: cand.decl_meta.sanitizer_defs.contains(&def),
                merged_keys: Vec::new(),
                merged_clones: Vec::new(),
            },
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "clone registration combines input, candidate, hashes, base map, and output plan"
)]
fn register_clone(
    input: &SpecDedupInput<'_>,
    cand: &CandidateOutput,
    ci: usize,
    cfid: FuncId,
    hash: CanonicalSpecHash,
    fact_digest: Digest,
    base_hash_by_def: &FastHashMap<DefId, (CanonicalSpecHash, FuncId)>,
    plan: &mut DedupPlan,
) {
    let outcome = &input.spec.specs[ci];
    let ci_u32 = u32::try_from(ci).unwrap_or(u32::MAX);
    let surviving = &cand.clone_surviving_params[ci];
    let base_arity = cand.clone_base_arity[ci];

    if surviving.len() == base_arity
        && let Some(&(bhash, bfid)) = base_hash_by_def.get(&outcome.def)
        && bhash == hash
    {
        let cid = CanonicalSpecId::Base(outcome.def);
        plan.table.clone_to_canonical[ci] = cid;
        plan.table.key_to_canonical.insert(outcome.key, cid);
        plan.cand_to_final_fid[cfid.index()] = bfid;
        let _ = plan.table.base_entries.get_mut(&outcome.def).map(|entry| {
            entry.merged_keys.push(outcome.key);
            entry.merged_clones.push(ci_u32);
        });
        return;
    }

    if let Some(&existing) = plan.table.hash_to_canonical.get(&hash) {
        plan.table.clone_to_canonical[ci] = existing;
        plan.table.key_to_canonical.insert(outcome.key, existing);
        if let CanonicalSpecId::Shared(s) = existing {
            let fid = FuncId(u32::try_from(cand.base_count + s as usize).unwrap_or(u32::MAX));
            plan.cand_to_final_fid[cfid.index()] = fid;
            let _ = plan.table.shared_entries.get_mut(s as usize).map(|entry| {
                entry.merged_keys.push(outcome.key);
                entry.merged_clones.push(ci_u32);
            });
        }
        return;
    }

    let s = u32::try_from(plan.table.shared_entries.len()).unwrap_or(u32::MAX);
    let cid = CanonicalSpecId::Shared(s);
    let final_fid = FuncId(u32::try_from(cand.base_count + s as usize).unwrap_or(u32::MAX));
    plan.dead_params_eliminated += base_arity.saturating_sub(surviving.len());
    plan.table.clone_to_canonical[ci] = cid;
    plan.table.key_to_canonical.insert(outcome.key, cid);
    plan.table.hash_to_canonical.insert(hash, cid);
    plan.cand_to_final_fid[cfid.index()] = final_fid;
    plan.shared_reps.push(cfid);
    plan.table.shared_entries.push(SpecDedupEntry {
        id: cid,
        hash,
        fact_digest,
        source_def: outcome.def,
        zir_func: Some(final_fid),
        surviving_params: surviving.clone(),
        effects: outcome.effects,
        facts: outcome.facts.clone(),
        is_cryptosafe: cand.decl_meta.cryptosafe_defs.contains(&outcome.def),
        is_sanitizer: cand.decl_meta.sanitizer_defs.contains(&outcome.def),
        merged_keys: vec![outcome.key],
        merged_clones: vec![ci_u32],
    });
}

/// Context for iterative callee-bound dataflow hashing on colliding callees.
pub(crate) struct DataflowHashCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) topo: &'a ModuleTopoDeps,
    pub(crate) interner: &'a Interner,
    pub(crate) caller_idx: usize,
    pub(crate) scc_stamp: &'a [u32],
    pub(crate) cur_stamp: u32,
    pub(crate) scc_ranks: &'a [u32],
    pub(crate) canon_hashes: &'a [CanonicalSpecHash],
}

struct DfFrame {
    rid: RegionId,
    nodes: Vec<NodeId>,
    cursor: usize,
    reg_h: Hasher,
}

enum DfWork {
    Region(Box<DfFrame>),
    Finish(NodeId, NodeKind, Vec<RegionId>),
}

/// Computes an α-invariant, callee-bound dataflow digest for `fid` (`O(V + E)`).
pub(crate) fn hash_callee_bound_dataflow(ctx: &DataflowHashCtx<'_>, fid: FuncId) -> Digest {
    let Some(func) = ctx.module.funcs.get(fid) else {
        return Digest::ZERO;
    };
    let (mut vals, mut regs) = (FastHashMap::default(), FastHashMap::default());
    let mut stack = vec![DfWork::Region(open_df_frame(
        ctx,
        func.body,
        &[],
        false,
        &mut vals,
    ))];
    while let Some(item) = stack.pop() {
        match item {
            DfWork::Region(mut frame) => {
                if frame.cursor < frame.nodes.len() {
                    let nid = frame.nodes[frame.cursor];
                    frame.cursor += 1;
                    step_df_node(ctx, frame, nid, &mut vals, &regs, &mut stack);
                } else {
                    let r_opt = ctx.module.regions.get(frame.rid);
                    let results = r_opt.map_or(&[][..], |r| r.results.as_slice());
                    frame.reg_h.write_u64(results.len() as u64);
                    for &rv in results {
                        let d = vals.get(&rv).copied().unwrap_or(Digest::ZERO);
                        frame.reg_h.write_digest(d);
                    }
                    regs.insert(frame.rid, frame.reg_h.finish());
                }
            }
            DfWork::Finish(nid, kind, children) => {
                let nd = hash_df_node(ctx, nid, kind, &children, &vals, &regs);
                record_df_node_outputs(ctx.module, nid, nd, &mut vals);
                if let Some(DfWork::Region(parent)) = stack.last_mut() {
                    parent.reg_h.write_digest(nd);
                }
            }
        }
    }
    regs.get(&func.body).copied().unwrap_or(Digest::ZERO)
}

fn open_df_frame(
    ctx: &DataflowHashCtx<'_>,
    rid: RegionId,
    fwd: &[ValueId],
    skip_first: bool,
    vals: &mut FastHashMap<ValueId, Digest>,
) -> Box<DfFrame> {
    let mut reg_h = Hasher::new(Domain::Zir);
    reg_h.write_tag(DF_TAGS[3]);
    let r_opt = ctx.module.regions.get(rid);
    let params = r_opt.map_or(&[][..], |r| r.params.as_slice());
    reg_h.write_u64(params.len() as u64);
    let skip = usize::from(skip_first);
    for (pi, &p) in params.iter().enumerate() {
        let mut ph = Hasher::new(Domain::Zir);
        ph.write_tag(DF_TAGS[0]);
        ph.write_u64(pi as u64);
        if pi >= skip
            && let Some(&fv) = fwd.get(pi - skip)
            && let Some(&fd) = vals.get(&fv)
        {
            ph.write_digest(fd);
        }
        vals.insert(p, ph.finish());
    }
    Box::new(DfFrame {
        rid,
        nodes: topo_order_region_nodes_with_deps(ctx.module, rid, ctx.topo),
        cursor: 0,
        reg_h,
    })
}

fn step_df_node(
    ctx: &DataflowHashCtx<'_>,
    mut frame: Box<DfFrame>,
    nid: NodeId,
    vals: &mut FastHashMap<ValueId, Digest>,
    regs: &FastHashMap<RegionId, Digest>,
    stack: &mut Vec<DfWork>,
) {
    let Some(node) = ctx.module.nodes.get(nid) else {
        stack.push(DfWork::Region(frame));
        return;
    };
    let kind = node.kind;
    let ins = ctx.module.node_inputs(nid).unwrap_or(&[]);
    let mut children: Vec<(RegionId, &[ValueId], bool)> = Vec::new();
    match kind {
        NodeKind::Gamma { branches } | NodeKind::ParBool { branches, .. } => {
            let is_g = matches!(kind, NodeKind::Gamma { .. });
            let fwd = if is_g {
                ins.get(1..).unwrap_or(&[])
            } else {
                ins
            };
            let bs = if is_g {
                ctx.module.gamma_branches(branches)
            } else {
                ctx.module.par_bool_branches(branches)
            };
            for &b in bs.unwrap_or(&[]) {
                children.push((b, fwd, false));
            }
        }
        NodeKind::Lambda { body, .. } => children.push((body, &[], false)),
        NodeKind::Theta { body } => children.push((body, ins, false)),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            children.push((body, ins, false));
            for arm in ctx.module.else_arms(arms).unwrap_or(&[]) {
                children.push((arm.handler, ins, true));
            }
            if let Some(d) = default_arm {
                children.push((d, ins, true));
            }
        }
        _ => {}
    }
    if children.is_empty() {
        let nd = hash_df_node(ctx, nid, kind, &[], vals, regs);
        frame.reg_h.write_digest(nd);
        record_df_node_outputs(ctx.module, nid, nd, vals);
        stack.push(DfWork::Region(frame));
        return;
    }
    let child_rids: Vec<RegionId> = children.iter().map(|&(r, _, _)| r).collect();
    stack.push(DfWork::Region(frame));
    stack.push(DfWork::Finish(nid, kind, child_rids));
    for (crid, fwd, skip_first) in children.into_iter().rev() {
        stack.push(DfWork::Region(open_df_frame(
            ctx, crid, fwd, skip_first, vals,
        )));
    }
}

fn hash_df_node(
    ctx: &DataflowHashCtx<'_>,
    nid: NodeId,
    kind: NodeKind,
    children: &[RegionId],
    vals: &FastHashMap<ValueId, Digest>,
    regs: &FastHashMap<RegionId, Digest>,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(DF_TAGS[1]);
    match kind {
        NodeKind::Const(cid) => {
            h.write_u8(1);
            if let Some(cv) = ctx.module.const_val(cid) {
                hash_const_val(&mut h, cv, Some(ctx.interner));
            }
        }
        NodeKind::LoadParam { index } => {
            h.write_u8(2);
            h.write_u32(index);
            let m = ctx.module;
            let reg = m.nodes.get(nid).and_then(|n| m.regions.get(n.region));
            let pd = reg
                .and_then(|r| r.params.get(index as usize))
                .and_then(|v| vals.get(v));
            h.write_digest(pd.copied().unwrap_or(Digest::ZERO));
        }
        NodeKind::Prim(op) => {
            h.write_u8(3);
            h.write_str(&format!("{op:?}"));
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            h.write_u8(4);
            let ci = callee.index();
            if ci == ctx.caller_idx {
                h.write_tag(DF_TAGS[4]);
            } else if ctx.scc_stamp.get(ci).copied() == Some(ctx.cur_stamp) {
                h.write_tag(DF_TAGS[5]);
                h.write_u32(ctx.scc_ranks.get(ci).copied().unwrap_or(0));
            } else {
                h.write_tag(DF_TAGS[6]);
                h.write_digest(ctx.canon_hashes.get(ci).map_or(Digest::ZERO, |c| c.0));
            }
        }
        NodeKind::ParBool { op, full_scan, .. } => {
            h.write_u8(6);
            h.write_u8(op as u8);
            h.write_bool(full_scan);
        }
        _ => h.write_u8(5),
    }
    for &iv in ctx.module.node_inputs(nid).unwrap_or(&[]) {
        h.write_digest(vals.get(&iv).copied().unwrap_or(Digest::ZERO));
    }
    for &crid in children {
        h.write_digest(regs.get(&crid).copied().unwrap_or(Digest::ZERO));
    }
    h.finish()
}

fn record_df_node_outputs(
    module: &ZirModule,
    nid: NodeId,
    nd: Digest,
    vals: &mut FastHashMap<ValueId, Digest>,
) {
    for (oi, &ov) in module.node_outputs(nid).unwrap_or(&[]).iter().enumerate() {
        let mut oh = Hasher::new(Domain::Zir);
        oh.write_tag(DF_TAGS[2]);
        oh.write_digest(nd);
        oh.write_u64(oi as u64);
        vals.insert(ov, oh.finish());
    }
}

#[cfg(test)]
mod tests {
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType};

    use super::*;

    #[test]
    fn callee_bound_dataflow_covers_load_param_else_default_self_and_peer() {
        let mut interner = Interner::new();
        let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
        let ps = [ParamSpec::new(int_f.clone())];
        let af = ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)));
        let one = std::slice::from_ref(&int_f);
        let mut b = ModuleBuilder::new();
        if let Ok((f0, b0, _)) = b.begin_function(interner.intern("f0"), &ps, true, sp)
            && let Ok((f1, b1, p1)) = b.begin_function(interner.intern("f1"), &ps, false, sp)
            && let Ok((_, lp0)) = b.emit_load_param(b0, 0, int_f.clone(), sp)
            && let Ok((eb, _)) = b.create_region(RegionKind::ElseBody, &[])
            && let Ok((_, sc)) = b.emit_apply(eb, ApplyTarget::Direct(f0), &[lp0], one, sp)
            && let Ok((ed, _)) = b.create_region(RegionKind::ElseHandler, &[af])
            && let Ok((_, pc)) = b.emit_apply(ed, ApplyTarget::Direct(f1), &[lp0], one, sp)
            && let Ok((_, eo)) = b.emit_else_handle(b0, eb, &[], Some(ed), &[], one, sp)
        {
            for (r, vs) in [(eb, &sc[..]), (ed, &pc[..]), (b0, &eo[..]), (b1, &p1[..1])] {
                let _ = b.set_region_results(r, vs);
            }
            let z = Digest::ZERO;
            let (ev, er) = (FastHashMap::default(), FastHashMap::default());
            let mut m = b.finish();
            let _ = m.regions.get_mut(b1).map(|r| r.nodes.push(NodeId(999)));
            let topo = ModuleTopoDeps::build(&m);
            let ch = [CanonicalSpecHash(z); 2];
            let ctx = DataflowHashCtx {
                module: &m,
                topo: &topo,
                interner: &interner,
                caller_idx: 0,
                scc_stamp: &[1, 1],
                cur_stamp: 1,
                scc_ranks: &[0, 1],
                canon_hashes: &ch,
            };
            assert_eq!(hash_callee_bound_dataflow(&ctx, FuncId(99)), z);
            assert_ne!(hash_callee_bound_dataflow(&ctx, f0), z);
            assert_ne!(hash_callee_bound_dataflow(&ctx, f1), z);
            for k in [NodeKind::Const(zed_zir::ConstId(99)), NodeKind::Return] {
                assert_ne!(hash_df_node(&ctx, NodeId(0), k, &[], &ev, &er), z);
            }
        }
    }
}
