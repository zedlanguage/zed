//! SCC grouping and self-contained [`TerminationCert`] assembly from
//! `zed-check` verdicts, AST metadata, and previously verified callees.

use zed_check::{
    DefTerminationVerdict, DescentOrigin, EndingVerdict, MemoryVerdict, SizeRel,
    TerminationProofKind, TerminationTable, TypedUnit,
};
use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_syntax::ast::AstArena;
use zed_verify::{
    ExternalCalleeObligation, SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge,
    TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationSccCert,
    build_constant_halving_witness_with_floor, build_linear_decrease_witness,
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
}

/// Groups analyzed callable definitions in `table.def_order` into exact SCCs
/// ordered callee-first so every external callee is verified before its caller.
pub(crate) fn group_verdicts_into_sccs(table: &TerminationTable) -> Vec<Vec<DefId>> {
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
/// or lacks extractable proof evidence (strictly fail-closed).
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

    let neg_defs: FastHashSet<DefId> = ctx
        .typed
        .rec_summary()
        .non_total_calls
        .iter()
        .filter_map(|s| s.enclosing_def)
        .collect();

    let member_specs = build_member_specs(ctx, members, &verdicts, &scc_set, &neg_defs);
    let num_descent_hint = verdicts.iter().find_map(|v| match &v.ending {
        EndingVerdict::AlwaysEnds(TerminationProofKind::NumericDescent {
            param_index,
            lower_bound,
            ..
        }) => Some((*param_index, lower_bound.clone())),
        _ => None,
    });
    let call_edges = build_call_edges(&verdicts, &local_idx, num_descent_hint.as_ref());
    let proof_ctx = ProofBuildCtx {
        ast: ctx.ast,
        typed: ctx.typed,
        decl_info: ctx.decl_info,
        interner: ctx.interner,
    };
    let proof = build_proof_witness(&proof_ctx, members, &verdicts, &call_edges, &local_idx)?;

    let claim_preallocated = verdicts.iter().any(|v| v.is_preallocated);
    let claimed_static_bytes = verdicts.iter().try_fold(0u64, |acc, v| match v.memory {
        MemoryVerdict::StaticBytes(b) => Some(acc.max(b)),
        _ => None,
    });

    Some(TerminationCert::new(TerminationSccCert {
        scc_id,
        members: member_specs,
        call_edges,
        proof,
        claim_preallocated,
        claimed_static_bytes,
    }))
}

fn build_member_specs(
    ctx: &CertBuildCtx<'_>,
    members: &[DefId],
    verdicts: &[&DefTerminationVerdict],
    scc_set: &FastHashSet<DefId>,
    neg_defs: &FastHashSet<DefId>,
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
                has_negative_mu_call: neg_defs.contains(&def_id),
                has_indirect_call,
                external_callees,
            }
        })
        .collect()
}

fn build_call_edges(
    verdicts: &[&DefTerminationVerdict],
    local_idx: &FastHashMap<DefId, u32>,
    num_descent_hint: Option<&(usize, Int)>,
) -> Vec<TermCallEdge> {
    let mut out = Vec::new();
    for v in verdicts {
        for g in &v.size_change_graphs {
            if let (Some(&caller), Some(&callee)) =
                (local_idx.get(&g.caller), local_idx.get(&g.callee))
            {
                out.push(translate_call_edge(g, caller, callee, num_descent_hint));
            }
        }
    }
    out
}

fn translate_call_edge(
    g: &zed_check::SizeChangeGraph,
    caller: u32,
    callee: u32,
    num_descent_hint: Option<&(usize, Int)>,
) -> TermCallEdge {
    let zero = Int::zero();
    let mut edges = Vec::with_capacity(g.edges.len());
    let mut numeric_witnesses = Vec::new();
    let mut seen_witness_slots: FastHashSet<(u32, u32)> = FastHashSet::default();
    for se in &g.edges {
        let src_param = se.src_param as u32;
        let dst_param = se.dst_param as u32;
        let slot_lb = match num_descent_hint {
            Some((param_idx, lb)) if se.src_param == *param_idx && se.dst_param == *param_idx => lb,
            _ => &zero,
        };
        let origin = match se.origin {
            DescentOrigin::StructuralSubterm => TermEdgeOrigin::StructuralSubterm,
            DescentOrigin::NumericDiff => {
                if se.rel == SizeRel::Strict && seen_witness_slots.insert((src_param, dst_param)) {
                    numeric_witnesses.push(SlotNumericWitness {
                        src_param,
                        dst_param,
                        witness: build_linear_decrease_witness(slot_lb, &Int::one()),
                    });
                }
                TermEdgeOrigin::NumericDiff
            }
            DescentOrigin::NumericDiv(d) => {
                if se.rel == SizeRel::Strict
                    && d >= 2
                    && seen_witness_slots.insert((src_param, dst_param))
                {
                    let halving_lb = if slot_lb >= &Int::one() {
                        slot_lb.clone()
                    } else {
                        Int::one()
                    };
                    numeric_witnesses.push(SlotNumericWitness {
                        src_param,
                        dst_param,
                        witness: build_constant_halving_witness_with_floor(d, &halving_lb),
                    });
                }
                TermEdgeOrigin::NumericDiv(d)
            }
            DescentOrigin::ExplicitMeasure => continue,
        };
        edges.push(TermSizeEdge {
            src_param,
            dst_param,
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
