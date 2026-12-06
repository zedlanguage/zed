//! SCC grouping and self-contained [`TerminationCert`] assembly from
//! `zed-check` verdicts, AST metadata, extracted guards, and previously
//! verified callees.

use zed_check::{
    DefTerminationVerdict, DescentOrigin, EndingVerdict, MemoryVerdict, SizeRel,
    TerminationProofKind, TerminationTable, TypedUnit,
};
use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_syntax::ast::{AstArena, ExprId};
use zed_verify::{
    ExternalCalleeObligation, SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge,
    TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationSccCert,
};

use crate::rec_effects::guards::{
    CallSiteFacts, build_call_numeric_witness, extract_callable_call_facts,
};
use crate::rec_effects_ast::DeclCertInfo;
use crate::rec_effects_proof::{ProofBuildCtx, build_proof_witness};

/// Verified status of previously checked external callees: `(is_proved_total, static_bytes)`.
pub(crate) type VerifiedCalleeMap = FastHashMap<DefId, (bool, Option<u64>)>;

/// Shared context for building SCC [`TerminationCert`] payloads.
pub(crate) struct CertBuildCtx<'a> {
    pub(crate) ast: &'a AstArena,
    pub(crate) typed: &'a TypedUnit,
    pub(crate) decl_info: &'a FastHashMap<DefId, DeclCertInfo>,
    pub(crate) interner: &'a Interner,
    pub(crate) verified_callees: &'a VerifiedCalleeMap,
    pub(crate) neg_defs: &'a FastHashSet<DefId>,
}

/// Groups analyzed callable definitions in `table.def_order` into exact SCCs
/// ordered callee-first so every external callee is verified before its caller.
///
/// Includes both direct call edges (`size_change_graphs`) and first-class
/// value-position callable references (`decl_info.fn_refs`) so `rec_effects`,
/// `zed-check` (`E_FUEL_SCC_MISMATCH`), `zed-kernel`, and `zed-codegen`
/// (`FuelSccPlan`) share one canonical SCC partition (`R4-R7-U1`).
pub(crate) fn group_verdicts_into_sccs(
    table: &TerminationTable,
    decl_info: &FastHashMap<DefId, DeclCertInfo>,
) -> Vec<Vec<DefId>> {
    let n = table.def_order.len();
    if n == 0 {
        return Vec::new();
    }
    let mut def_to_pos: FastHashMap<DefId, usize> =
        FastHashMap::with_capacity_and_hasher(n, Default::default());
    for (idx, &d) in table.def_order.iter().enumerate() {
        def_to_pos.insert(d, idx);
    }
    let mut gb = DiGraphBuilder::with_nodes(n);
    for (u, &def_id) in table.def_order.iter().enumerate() {
        if let Some(verdict) = table.get(def_id) {
            for g in &verdict.size_change_graphs {
                if let Some(&v) = def_to_pos.get(&g.callee) {
                    gb.add_edge(NodeId(u as u32), NodeId(v as u32));
                }
            }
        }
        if let Some(info) = decl_info.get(&def_id) {
            for &target in &info.fn_refs {
                if let Some(&v) = def_to_pos.get(&target) {
                    gb.add_edge(NodeId(u as u32), NodeId(v as u32));
                }
            }
        }
    }
    let scc = tarjan_scc(&gb.build());
    let mut groups: Vec<(usize, Vec<DefId>)> = Vec::with_capacity(scc.components.len());
    for comp in scc.components {
        let mut members: Vec<DefId> = comp
            .iter()
            .map(|&nid| table.def_order[nid.index()])
            .collect();
        members.sort_unstable_by_key(|d| def_to_pos[d]);
        let min_pos = members.first().map_or(usize::MAX, |d| def_to_pos[d]);
        groups.push((min_pos, members));
    }
    groups.sort_unstable_by_key(|(min_pos, _)| *min_pos);
    groups.into_iter().map(|(_, members)| members).collect()
}

/// Synthesizes a self-contained [`TerminationCert`] for one SCC of callable
/// definitions, returning `None` when any member is `EndingVerdict::Unproved`
/// or lacks extractable grounded proof evidence (strictly fail-closed).
pub(crate) fn build_scc_termination_cert(
    ctx: &CertBuildCtx<'_>,
    scc_id: u32,
    members: &[DefId],
) -> Option<TerminationCert> {
    let table = ctx.typed.termination_table();
    let verdicts: Vec<&DefTerminationVerdict> =
        members.iter().filter_map(|d| table.get(*d)).collect();
    if verdicts.len() != members.len() {
        return None;
    }

    let mut local_idx: FastHashMap<DefId, u32> = FastHashMap::default();
    let mut scc_set: FastHashSet<DefId> = FastHashSet::default();
    for (i, &d) in members.iter().enumerate() {
        local_idx.insert(d, i as u32);
        scc_set.insert(d);
    }

    let member_specs = build_member_specs(ctx, members, &verdicts, &scc_set);
    let call_facts = collect_scc_call_facts(ctx, members, &verdicts, &scc_set);
    let slot_floors = infer_scc_slot_floors(&verdicts, &local_idx, &call_facts);
    let (call_edges, edge_exprs) =
        build_call_edges(&verdicts, &local_idx, &call_facts, &slot_floors);

    let proof_ctx = ProofBuildCtx {
        ast: ctx.ast,
        typed: ctx.typed,
        decl_info: ctx.decl_info,
        interner: ctx.interner,
        call_facts: &call_facts,
        edge_exprs: &edge_exprs,
        slot_floors: &slot_floors,
    };
    let proof = build_proof_witness(&proof_ctx, members, &verdicts, &call_edges, &local_idx)?;

    let claim_preallocated = verdicts.iter().any(|v| v.is_preallocated);
    let claimed_static_bytes = if claim_preallocated {
        compute_claimed_static_bytes(&member_specs, &verdicts)
    } else {
        None
    };

    Some(TerminationCert::new(TerminationSccCert {
        scc_id,
        members: member_specs,
        call_edges,
        proof,
        claim_preallocated,
        claimed_static_bytes,
    }))
}

fn compute_claimed_static_bytes(
    member_specs: &[TerminationMemberSpec],
    verdicts: &[&DefTerminationVerdict],
) -> Option<u64> {
    let checker_max = verdicts.iter().try_fold(0u64, |acc, v| match v.memory {
        MemoryVerdict::StaticBytes(b) => Some(acc.max(b)),
        _ => None,
    });
    let mut max_frame = 0u64;
    let mut max_ext = 0u64;
    for m in member_specs {
        max_frame = max_frame.max(m.own_frame_bytes);
        for ext in &m.external_callees {
            max_ext = max_ext.max(ext.static_bytes?);
        }
    }
    let stage_req = max_frame.checked_add(max_ext)?;
    Some(stage_req.max(checker_max.unwrap_or(0)))
}

fn collect_scc_call_facts(
    ctx: &CertBuildCtx<'_>,
    members: &[DefId],
    verdicts: &[&DefTerminationVerdict],
    scc_set: &FastHashSet<DefId>,
) -> FastHashMap<ExprId, CallSiteFacts> {
    let mut all = FastHashMap::default();
    for (&def_id, v) in members.iter().zip(verdicts.iter()) {
        let targets: FastHashSet<ExprId> = v
            .size_change_graphs
            .iter()
            .filter(|g| scc_set.contains(&g.callee))
            .map(|g| g.call_expr)
            .collect();
        if targets.is_empty() {
            continue;
        }
        if let Some(info) = ctx.decl_info.get(&def_id) {
            let map = extract_callable_call_facts(
                ctx.ast,
                ctx.typed,
                ctx.interner,
                def_id,
                info,
                &targets,
            );
            all.extend(map);
        }
    }
    all
}

/// Computes a consistent floor lower bound for every `(member_idx, param)` slot
/// across all intra-SCC edges (aligning halving slots on `>= 1` and linear slots
/// on `NumericDescent::lower_bound` or `0` / `min_guard - 1`).
fn infer_scc_slot_floors(
    verdicts: &[&DefTerminationVerdict],
    local_idx: &FastHashMap<DefId, u32>,
    call_facts: &FastHashMap<ExprId, CallSiteFacts>,
) -> FastHashMap<(u32, u32), Int> {
    let mut floors: FastHashMap<(u32, u32), Int> = FastHashMap::default();
    let mut halving_slots: FastHashSet<(u32, u32)> = FastHashSet::default();
    let mut min_guard: FastHashMap<(u32, u32), Int> = FastHashMap::default();

    for v in verdicts {
        if let EndingVerdict::AlwaysEnds(TerminationProofKind::NumericDescent {
            param_index,
            lower_bound,
            ..
        }) = &v.ending
            && let Some(&u) = local_idx.get(&v.def_id)
        {
            floors.insert((u, *param_index as u32), lower_bound.clone());
        }
        for g in &v.size_change_graphs {
            let (Some(&caller), Some(&callee)) =
                (local_idx.get(&g.caller), local_idx.get(&g.callee))
            else {
                continue;
            };
            let facts = call_facts.get(&g.call_expr);
            for se in &g.edges {
                let src = (caller, se.src_param as u32);
                let dst = (callee, se.dst_param as u32);
                if matches!(se.origin, DescentOrigin::NumericDiv(d) if d >= 2)
                    && se.rel == SizeRel::Strict
                {
                    halving_slots.insert(src);
                    halving_slots.insert(dst);
                }
                if let Some(lb) = facts.and_then(|f| f.param_lbs.get(&(se.src_param as u32))) {
                    min_guard
                        .entry(src)
                        .and_modify(|cur| {
                            if lb < cur {
                                *cur = lb.clone();
                            }
                        })
                        .or_insert_with(|| lb.clone());
                }
            }
        }
    }

    for (slot, guard) in min_guard {
        let strict_floor = if halving_slots.contains(&slot) && guard >= Int::from(2) {
            Int::one()
        } else if guard >= Int::one() {
            Int::zero()
        } else {
            guard.sub(&Int::one())
        };
        floors
            .entry(slot)
            .and_modify(|cur| {
                if *cur >= guard {
                    *cur = strict_floor.clone();
                }
            })
            .or_insert(strict_floor);
    }
    floors
}

fn build_member_specs(
    ctx: &CertBuildCtx<'_>,
    members: &[DefId],
    verdicts: &[&DefTerminationVerdict],
    scc_set: &FastHashSet<DefId>,
) -> Vec<TerminationMemberSpec> {
    let table = ctx.typed.termination_table();
    members
        .iter()
        .zip(verdicts.iter())
        .map(|(&def_id, v)| {
            let info = ctx.decl_info.get(&def_id);
            let name = ctx
                .interner
                .resolve(v.name)
                .filter(|s| !s.is_empty())
                .unwrap_or("?")
                .to_owned();
            let param_count = info.map_or(0, |i| i.param_names.len() as u32);
            let own_frame_bytes = info.map_or(16, |i| i.own_frame_bytes);
            let has_indirect_call = info.is_some_and(|i| {
                i.has_indirect_call || i.callback_defs.iter().any(|c| scc_set.contains(c))
            });
            let has_heap_alloc = info.is_some_and(|i| i.has_heap_alloc) || has_indirect_call;
            let has_combinator_alloc = matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(TerminationProofKind::FiniteCombinator { .. })
            );
            let external_callees = info
                .map(|i| {
                    i.callees
                        .iter()
                        .filter(|c| !scc_set.contains(*c) && table.get(**c).is_some())
                        .map(|c| {
                            let cname = table
                                .get(*c)
                                .and_then(|cv| ctx.interner.resolve(cv.name))
                                .unwrap_or("?")
                                .to_owned();
                            let (is_proved_total, static_bytes) = ctx
                                .verified_callees
                                .get(c)
                                .copied()
                                .unwrap_or((false, None));
                            ExternalCalleeObligation {
                                name: cname,
                                is_proved_total,
                                static_bytes,
                            }
                        })
                        .collect()
                })
                .unwrap_or_default();

            TerminationMemberSpec {
                name,
                param_count,
                own_frame_bytes,
                has_heap_alloc,
                has_combinator_alloc,
                has_negative_mu_call: ctx.neg_defs.contains(&def_id),
                has_indirect_call,
                external_callees,
            }
        })
        .collect()
}

fn build_call_edges(
    verdicts: &[&DefTerminationVerdict],
    local_idx: &FastHashMap<DefId, u32>,
    call_facts: &FastHashMap<ExprId, CallSiteFacts>,
    slot_floors: &FastHashMap<(u32, u32), Int>,
) -> (Vec<TermCallEdge>, Vec<ExprId>) {
    let mut out = Vec::new();
    let mut exprs = Vec::new();
    for v in verdicts {
        for g in &v.size_change_graphs {
            if let (Some(&caller), Some(&callee)) =
                (local_idx.get(&g.caller), local_idx.get(&g.callee))
            {
                let facts = call_facts.get(&g.call_expr);
                out.push(translate_call_edge(g, caller, callee, facts, slot_floors));
                exprs.push(g.call_expr);
            }
        }
    }
    (out, exprs)
}

fn translate_call_edge(
    g: &zed_check::SizeChangeGraph,
    caller: u32,
    callee: u32,
    facts: Option<&CallSiteFacts>,
    slot_floors: &FastHashMap<(u32, u32), Int>,
) -> TermCallEdge {
    let zero = Int::zero();
    let mut edges = Vec::with_capacity(g.edges.len());
    let mut numeric_witnesses = Vec::new();
    let mut seen_witness_slots: FastHashSet<(u32, u32)> = FastHashSet::default();

    // Emit strict numeric witnesses first so duplicate weak edges on the same slot do not mask strict evidence.
    for pass_strict in [true, false] {
        for se in &g.edges {
            let is_strict = se.rel == SizeRel::Strict;
            if is_strict != pass_strict {
                continue;
            }
            if matches!(
                se.origin,
                DescentOrigin::NumericDiff | DescentOrigin::NumericDiv(_)
            ) {
                let src_param = se.src_param as u32;
                let dst_param = se.dst_param as u32;
                let floor_lb = slot_floors.get(&(caller, src_param)).unwrap_or(&zero);
                if let Some(cf) = facts
                    && seen_witness_slots.insert((src_param, dst_param))
                    && let Some(witness) = build_call_numeric_witness(
                        cf, src_param, dst_param, se.rel, se.origin, floor_lb,
                    )
                {
                    numeric_witnesses.push(SlotNumericWitness {
                        src_param,
                        dst_param,
                        witness,
                    });
                }
            }
        }
    }

    for se in &g.edges {
        let origin = match se.origin {
            DescentOrigin::StructuralSubterm => TermEdgeOrigin::StructuralSubterm,
            DescentOrigin::NumericDiff => TermEdgeOrigin::NumericDiff,
            DescentOrigin::NumericDiv(d) => TermEdgeOrigin::NumericDiv(d),
            DescentOrigin::ExplicitMeasure => continue,
        };
        edges.push(TermSizeEdge {
            src_param: se.src_param as u32,
            dst_param: se.dst_param as u32,
            rel: match se.rel {
                SizeRel::Strict => TermSizeRel::Strict,
                SizeRel::Weak => TermSizeRel::Weak,
            },
            origin,
        });
    }
    TermCallEdge {
        caller,
        callee,
        edges,
        is_tail_call: g.is_tail_call,
        numeric_witnesses,
    }
}
