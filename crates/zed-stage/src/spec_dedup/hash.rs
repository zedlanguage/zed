//! Strictly `O(V + E)` α-invariant canonical hashing (`CanonicalSpecHash`) and
//! SCC-aware post-fold deduplication plan solver for [`crate::spec_dedup`].

#![forbid(unsafe_code)]

use zed_check::effects::{ExternalEffects, FactSummary};
use zed_ds::{DiGraph, Id, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_zir::hash::alpha_hash_funcs;
use zed_zir::{ApplyTarget, FuncId, NodeKind, ZirModule};

use crate::StageError;
use crate::residual_topo::{ModuleTopoDeps, push_child_regions};
use crate::spec_dedup::fold::CandidateOutput;
use crate::spec_dedup::hash_plan::{
    DataflowHashCtx, assemble_dedup_plan, hash_callee_bound_dataflow,
};
use crate::spec_dedup::{
    CanonicalSpecHash, SpecDedupInput, SpecDedupTable, compute_canonical_spec_hash,
    hash_canonical_facts,
};

const TAG_SCC_GROUP: u8 = 0x74;
const TAG_CANON_FACTS: u8 = 0x75;
const TAG_SELF_CALL: u8 = 0x76;
const TAG_PEER_CALL: u8 = 0x77;
const TAG_EXT_CALLEE: u8 = 0x78;

/// Finalized Level-2 deduplication plan ready for compact `ResidualZir` emission.
pub(crate) struct DedupPlan {
    pub(crate) table: SpecDedupTable,
    /// Representative candidate [`FuncId`] for each `CanonicalSpecId::Shared(s)`.
    pub(crate) shared_reps: Vec<FuncId>,
    /// Mapping from every candidate `FuncId` index to its final emitted `FuncId`.
    pub(crate) cand_to_final_fid: Vec<FuncId>,
    /// Total dead parameters eliminated across all emitted shared functions.
    pub(crate) dead_params_eliminated: usize,
}

#[derive(Clone, Copy)]
pub(crate) enum CandRole {
    Base(Option<DefId>),
    Clone(usize),
}

pub(crate) fn compute_dedup_plan(
    input: &SpecDedupInput<'_>,
    cand: &CandidateOutput,
    interner: &Interner,
) -> Result<DedupPlan, StageError> {
    let f_count = cand.module.funcs.len();
    let alpha_digests = alpha_hash_funcs(&cand.module, interner)?;
    let roles = build_cand_roles(input, cand, f_count);
    let (call_graph, call_edges) = build_cand_call_graph(&cand.module);
    let sccs = tarjan_scc(&call_graph);

    let local_facts = compute_local_facts(input, cand, &roles, interner);
    let (canon_hashes, fact_digests) = solve_scc_canonical_hashes(
        &cand.module,
        interner,
        &alpha_digests,
        &local_facts,
        &call_graph,
        &call_edges,
        &sccs.components,
    );

    Ok(assemble_dedup_plan(
        input,
        cand,
        &roles,
        &sccs.components,
        &canon_hashes,
        &fact_digests,
    ))
}

fn build_cand_roles(
    input: &SpecDedupInput<'_>,
    cand: &CandidateOutput,
    f_count: usize,
) -> Vec<CandRole> {
    let mut roles = vec![CandRole::Base(None); f_count];
    for (def, &base_fid) in input.func_ids.iter() {
        if let Some(&cand_fid) = cand.base_cand_fids.get(base_fid.index())
            && cand_fid.index() < f_count
        {
            roles[cand_fid.index()] = CandRole::Base(Some(def));
        }
    }
    for (ci, opt_fid) in cand.clone_cand_fids.iter().enumerate() {
        if let Some(cfid) = opt_fid
            && cfid.index() < f_count
        {
            roles[cfid.index()] = CandRole::Clone(ci);
        }
    }
    roles
}

fn build_cand_call_graph(module: &ZirModule) -> (DiGraph, Vec<Vec<FuncId>>) {
    let f_count = module.funcs.len();
    let mut graph_edges: Vec<(DsNodeId, DsNodeId)> = Vec::new();
    let mut edges: Vec<Vec<FuncId>> = vec![Vec::new(); f_count];
    let mut rstack = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let fidx = fid.index();
        rstack.clear();
        rstack.push(func.body);
        while let Some(rid) = rstack.pop() {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
                    && callee.index() < f_count
                {
                    edges[fidx].push(callee);
                    graph_edges.push((DsNodeId(fid.0), DsNodeId(callee.0)));
                } else {
                    push_child_regions(module, node.kind, &mut rstack);
                }
            }
        }
    }
    (DiGraph::from_edges(f_count, &graph_edges), edges)
}

fn compute_local_facts(
    input: &SpecDedupInput<'_>,
    cand: &CandidateOutput,
    roles: &[CandRole],
    interner: &Interner,
) -> Vec<Digest> {
    let empty_facts = FactSummary::empty();
    roles
        .iter()
        .map(|&role| match role {
            CandRole::Base(opt_def) => {
                let effects = opt_def.map_or(ExternalEffects::PURE, |d| input.spec.fn_effects(d));
                let facts = opt_def
                    .and_then(|d| input.spec.fn_facts(d))
                    .unwrap_or(&empty_facts);
                let is_cs = opt_def.is_some_and(|d| cand.decl_meta.cryptosafe_defs.contains(&d));
                let is_san = opt_def.is_some_and(|d| cand.decl_meta.sanitizer_defs.contains(&d));
                let fuel = opt_def.and_then(|d| {
                    input
                        .typed
                        .termination_table()
                        .verdicts
                        .get(&d)
                        .and_then(|v| v.fuel_limit)
                });
                hash_canonical_facts(effects, facts, is_cs, is_san, fuel, interner)
            }
            CandRole::Clone(ci) => {
                let out = &input.spec.specs[ci];
                let is_cs = cand.decl_meta.cryptosafe_defs.contains(&out.def);
                let is_san = cand.decl_meta.sanitizer_defs.contains(&out.def);
                let fuel = input
                    .typed
                    .termination_table()
                    .verdicts
                    .get(&out.def)
                    .and_then(|v| v.fuel_limit);
                hash_canonical_facts(out.effects, &out.facts, is_cs, is_san, fuel, interner)
            }
        })
        .collect()
}

struct SccHashCtx<'a> {
    module: &'a ZirModule,
    interner: &'a Interner,
    alpha_digests: &'a zed_ds::DenseMap<FuncId, Digest>,
    call_edges: &'a [Vec<FuncId>],
    scc_stamp: &'a [u32],
    cur_stamp: u32,
    canon_hashes: &'a [CanonicalSpecHash],
}

struct RankedMember {
    old_rank: u32,
    alpha: Digest,
    local_f: Digest,
    key_d: Digest,
    df: Option<Digest>,
    ui: usize,
}

fn solve_scc_canonical_hashes(
    module: &ZirModule,
    interner: &Interner,
    alpha_digests: &zed_ds::DenseMap<FuncId, Digest>,
    local_facts: &[Digest],
    call_graph: &DiGraph,
    call_edges: &[Vec<FuncId>],
    components: &[Vec<DsNodeId>],
) -> (Vec<CanonicalSpecHash>, Vec<Digest>) {
    let n = local_facts.len();
    let mut canon_hashes = vec![CanonicalSpecHash(Digest::ZERO); n];
    let mut fact_digests = vec![Digest::ZERO; n];
    let mut scc_stamp = vec![0u32; n];
    let mut scc_ranks = vec![0u32; n];
    let mut lazy_topo: Option<ModuleTopoDeps> = None;

    for (scc_idx, comp) in components.iter().enumerate() {
        let stamp = u32::try_from(scc_idx + 1).unwrap_or(u32::MAX);
        for &u in comp {
            scc_stamp[u.index()] = stamp;
        }
        let is_recursive = comp.len() > 1
            || comp
                .first()
                .is_some_and(|&u| call_graph.successors(u).contains(&u));

        let ctx = SccHashCtx {
            module,
            interner,
            alpha_digests,
            call_edges,
            scc_stamp: &scc_stamp,
            cur_stamp: stamp,
            canon_hashes: &canon_hashes,
        };
        let mut ranked = init_scc_ranked(&ctx, comp, local_facts, &scc_ranks, &mut lazy_topo);
        let distinct = assign_scc_ranks(&mut ranked, &mut scc_ranks);
        if comp.len() > 1 && distinct > 1 {
            refine_scc_ranks_1wl(&ctx, &mut ranked, &mut scc_ranks, distinct, &mut lazy_topo);
        }
        let group_digest = is_recursive.then(|| hash_scc_group(&ranked));

        for m in &ranked {
            let cf = if group_digest.is_some() {
                hash_member_canonical_facts(
                    m.ui,
                    m.local_f,
                    group_digest,
                    m.df,
                    &call_edges[m.ui],
                    &scc_stamp,
                    stamp,
                    &scc_ranks,
                    &canon_hashes,
                )
            } else {
                m.key_d
            };
            fact_digests[m.ui] = cf;
            canon_hashes[m.ui] = compute_canonical_spec_hash(m.alpha, cf);
        }
    }
    (canon_hashes, fact_digests)
}

fn init_scc_ranked(
    ctx: &SccHashCtx<'_>,
    comp: &[DsNodeId],
    local_facts: &[Digest],
    scc_ranks: &[u32],
    lazy_topo: &mut Option<ModuleTopoDeps>,
) -> Vec<RankedMember> {
    let mut ranked: Vec<RankedMember> = comp
        .iter()
        .map(|&u| {
            let ui = u.index();
            let alpha = ctx
                .alpha_digests
                .get(FuncId(u.0))
                .copied()
                .unwrap_or(Digest::ZERO);
            let local_f = local_facts[ui];
            let df = maybe_hash_colliding_dataflow(ctx, lazy_topo, ui, scc_ranks);
            let key_d = hash_member_canonical_facts(
                ui,
                local_f,
                None,
                df,
                &ctx.call_edges[ui],
                ctx.scc_stamp,
                ctx.cur_stamp,
                scc_ranks,
                ctx.canon_hashes,
            );
            RankedMember {
                old_rank: 0,
                alpha,
                local_f,
                key_d,
                df,
                ui,
            }
        })
        .collect();
    ranked.sort_unstable_by_key(|m| (m.old_rank, m.alpha, m.local_f, m.key_d));
    ranked
}

fn maybe_hash_colliding_dataflow(
    ctx: &SccHashCtx<'_>,
    lazy_topo: &mut Option<ModuleTopoDeps>,
    ui: usize,
    scc_ranks: &[u32],
) -> Option<Digest> {
    if !func_has_colliding_callees(ctx, ui, scc_ranks) {
        return None;
    }
    let topo = lazy_topo.get_or_insert_with(|| ModuleTopoDeps::build(ctx.module));
    let df_ctx = DataflowHashCtx {
        module: ctx.module,
        topo,
        interner: ctx.interner,
        caller_idx: ui,
        scc_stamp: ctx.scc_stamp,
        cur_stamp: ctx.cur_stamp,
        scc_ranks,
        canon_hashes: ctx.canon_hashes,
    };
    Some(hash_callee_bound_dataflow(
        &df_ctx,
        FuncId(u32::try_from(ui).unwrap_or(u32::MAX)),
    ))
}

fn func_has_colliding_callees(ctx: &SccHashCtx<'_>, ui: usize, scc_ranks: &[u32]) -> bool {
    let edges = &ctx.call_edges[ui];
    if edges.len() < 2 {
        return false;
    }
    let mut seen: FastHashMap<Digest, (u8, u32, Digest)> = FastHashMap::default();
    for &callee in edges {
        let ci = callee.index();
        let alpha = ctx
            .alpha_digests
            .get(callee)
            .copied()
            .unwrap_or(Digest::ZERO);
        let id = if ci == ui {
            (0u8, 0u32, Digest::ZERO)
        } else if ctx.scc_stamp[ci] == ctx.cur_stamp {
            (1u8, scc_ranks[ci], Digest::ZERO)
        } else {
            (2u8, 0u32, ctx.canon_hashes[ci].as_digest())
        };
        if let Some(&prev) = seen.get(&alpha)
            && prev != id
        {
            return true;
        }
        seen.insert(alpha, id);
    }
    false
}

fn refine_scc_ranks_1wl(
    ctx: &SccHashCtx<'_>,
    ranked: &mut [RankedMember],
    scc_ranks: &mut [u32],
    mut prev_distinct: usize,
    lazy_topo: &mut Option<ModuleTopoDeps>,
) {
    for _ in 0..ranked.len() {
        for m in ranked.iter_mut() {
            m.df = maybe_hash_colliding_dataflow(ctx, lazy_topo, m.ui, scc_ranks);
            m.key_d = hash_member_canonical_facts(
                m.ui,
                m.local_f,
                None,
                m.df,
                &ctx.call_edges[m.ui],
                ctx.scc_stamp,
                ctx.cur_stamp,
                scc_ranks,
                ctx.canon_hashes,
            );
        }
        ranked.sort_unstable_by_key(|m| (m.old_rank, m.alpha, m.local_f, m.key_d));
        let next_distinct = assign_scc_ranks(ranked, scc_ranks);
        if next_distinct <= prev_distinct {
            break;
        }
        prev_distinct = next_distinct;
    }
}

fn hash_scc_group(ranked: &[RankedMember]) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_SCC_GROUP);
    h.write_u64(ranked.len() as u64);
    for m in ranked {
        h.write_digest(m.alpha);
        h.write_digest(m.local_f);
        h.write_digest(m.key_d);
    }
    h.finish()
}

fn assign_scc_ranks(ranked: &mut [RankedMember], scc_ranks: &mut [u32]) -> usize {
    let mut prev: Option<(u32, Digest, Digest, Digest)> = None;
    let mut cur_rank: u32 = 0;
    let mut distinct: usize = 0;
    for m in ranked.iter_mut() {
        let key = (m.old_rank, m.alpha, m.local_f, m.key_d);
        if prev != Some(key) {
            if prev.is_some() {
                cur_rank = cur_rank.saturating_add(1);
            }
            distinct += 1;
            prev = Some(key);
        }
        m.old_rank = cur_rank;
        scc_ranks[m.ui] = cur_rank;
    }
    distinct
}

#[expect(
    clippy::too_many_arguments,
    reason = "member fact hashing combines local facts, SCC group digest, call edges, stamps, ranks, and settled callee hashes"
)]
fn hash_member_canonical_facts(
    ui: usize,
    local_f: Digest,
    group_digest: Option<Digest>,
    dataflow_digest: Option<Digest>,
    edges: &[FuncId],
    scc_stamp: &[u32],
    cur_stamp: u32,
    scc_ranks: &[u32],
    canon_hashes: &[CanonicalSpecHash],
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_CANON_FACTS);
    h.write_digest(local_f);
    h.write_option(group_digest.as_ref(), |h, &d| h.write_digest(d));
    h.write_option(dataflow_digest.as_ref(), |h, &d| h.write_digest(d));
    h.write_u64(edges.len() as u64);
    for &callee in edges {
        let ci = callee.index();
        if ci == ui {
            h.write_tag(TAG_SELF_CALL);
        } else if scc_stamp[ci] == cur_stamp {
            h.write_tag(TAG_PEER_CALL);
            h.write_u32(scc_ranks[ci]);
        } else {
            h.write_tag(TAG_EXT_CALLEE);
            h.write_digest(canon_hashes[ci].as_digest());
        }
    }
    h.finish()
}
