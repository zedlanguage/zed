//! Fail-closed `zed-verify` replay, SCC binding validation, `CompileDag`
//! `Effects` wiring, and Euler-tour `.fold`/`.map` publication helpers for
//! [`crate::rec_effects`].

use zed_check::{
    CallBound, DefTerminationVerdict, EndingVerdict, MemoryVerdict, TerminationProofKind, TypedUnit,
};
use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_verify::{
    Grade, TerminationCert, TerminationProofWitness, TerminationVerifyError, VerifiedCalleeContext,
    VerifiedCalleeInfo, VerifiedTerminationReport, ZirTerminationContext, decode_termination_cert,
    encode_termination_cert, verify_termination_cert,
};
use zed_zir::{FuncId, ZirModule};

use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use crate::rec_effects::{
    CompiledRecEffect, PublishedEndingVerdict, PublishedEulerKind, PublishedEulerOp,
    RecEffectsTable, VerifiedSccEffects,
};
use crate::rec_effects_ast::DeclCertInfo;
use crate::rec_effects_cert::VerifiedCalleeMap;

/// Mutable publication accumulator threading verified callee facts across SCCs.
pub(crate) struct PublishState {
    pub(crate) table: RecEffectsTable,
    pub(crate) verified_callees: VerifiedCalleeMap,
    pub(crate) def_to_scc: FastHashMap<DefId, (u32, CompileNodeId)>,
}

impl PublishState {
    pub(crate) fn new() -> Self {
        Self {
            table: RecEffectsTable::default(),
            verified_callees: FastHashMap::default(),
            def_to_scc: FastHashMap::default(),
        }
    }

    pub(crate) fn publish_scc(
        &mut self,
        scc_id: u32,
        dag_node: CompileNodeId,
        members: Vec<DefId>,
        verdicts: &[&DefTerminationVerdict],
        cert: Option<TerminationCert>,
        interner: Option<&Interner>,
    ) {
        let (mut encoded_cert, mut report, mut verify_error) =
            verify_cert_fail_closed(cert.as_ref());
        let bound = match (cert.as_ref(), report.as_ref()) {
            (Some(c), Some(rep)) => {
                match bind_verified_endings(scc_id, &members, verdicts, c, rep, interner) {
                    Ok(endings) => Some(endings),
                    Err(err) => {
                        encoded_cert = None;
                        report = None;
                        verify_error = Some(err);
                        None
                    }
                }
            }
            _ => None,
        };

        let outcome = SccOutcome {
            scc_id,
            dag_node,
            report: report.as_ref(),
            verify_error: verify_error.as_ref(),
        };
        for (idx, (&def_id, v)) in members.iter().zip(verdicts.iter()).enumerate() {
            let ending_opt = bound.as_ref().map(|es| &es[idx]);
            self.publish_member_effect(&outcome, def_id, v, ending_opt);
        }

        self.table.effects_nodes.insert(scc_id, dag_node);
        self.table.sccs.push(VerifiedSccEffects {
            scc_id,
            dag_node,
            members,
            cert,
            encoded_cert,
            report,
            verify_error,
        });
    }

    fn publish_member_effect(
        &mut self,
        outcome: &SccOutcome<'_>,
        def_id: DefId,
        v: &DefTerminationVerdict,
        bound_ending: Option<&PublishedEndingVerdict>,
    ) {
        let (ending, call_bound, memory) = match (bound_ending, outcome.report) {
            (Some(end), Some(rep)) => (end.clone(), v.call_bound, published_memory(v.memory, rep)),
            _ => {
                let reason = match &v.ending {
                    EndingVerdict::Unproved(w) => Some(w.reason),
                    _ => None,
                };
                (
                    PublishedEndingVerdict::Unproved {
                        reason,
                        verify_error: outcome.verify_error.cloned(),
                    },
                    CallBound::Unbounded,
                    MemoryVerdict::Unbounded,
                )
            }
        };
        let proved_total = matches!(ending, PublishedEndingVerdict::AlwaysEnds { .. });
        let static_b = match memory {
            MemoryVerdict::StaticBytes(b) => Some(b),
            _ => None,
        };
        self.verified_callees
            .insert(def_id, (proved_total, static_b));
        self.def_to_scc
            .insert(def_id, (outcome.scc_id, outcome.dag_node));
        self.table.defs.insert(
            def_id,
            CompiledRecEffect {
                def_id,
                name: v.name,
                scc_id: outcome.scc_id,
                dag_effects_node: outcome.dag_node,
                ending,
                call_bound,
                memory,
                cert_digest: outcome.report.map(|r| r.digest),
                verified_report: outcome.report.cloned(),
            },
        );
        self.table.def_order.push(def_id);
    }
}

struct SccOutcome<'a> {
    scc_id: u32,
    dag_node: CompileNodeId,
    report: Option<&'a VerifiedTerminationReport>,
    verify_error: Option<&'a TerminationVerifyError>,
}

fn verify_cert_fail_closed(
    cert: Option<&TerminationCert>,
) -> (
    Option<Vec<u8>>,
    Option<VerifiedTerminationReport>,
    Option<TerminationVerifyError>,
) {
    let Some(c) = cert else {
        return (None, None, None);
    };
    let bytes = encode_termination_cert(c);
    match decode_termination_cert(&bytes)
        .map_err(TerminationVerifyError::from)
        .and_then(|decoded| verify_termination_cert(&decoded))
    {
        Ok(rep) => (Some(bytes), Some(rep), None),
        Err(err) => (None, None, Some(err)),
    }
}

fn bind_verified_endings(
    scc_id: u32,
    members: &[DefId],
    verdicts: &[&DefTerminationVerdict],
    cert: &TerminationCert,
    rep: &VerifiedTerminationReport,
    interner: Option<&Interner>,
) -> Result<Vec<PublishedEndingVerdict>, TerminationVerifyError> {
    if members.len() != verdicts.len() {
        return Err(TerminationVerifyError::SccBindingMismatch {
            detail: "members and verdicts length mismatch",
        });
    }
    if rep.scc_id != scc_id {
        return Err(TerminationVerifyError::SccBindingMismatch {
            detail: "certificate scc_id does not match target SCC",
        });
    }
    if rep.member_count != members.len() || cert.scc.members.len() != members.len() {
        return Err(TerminationVerifyError::SccBindingMismatch {
            detail: "certificate member_count does not match target SCC",
        });
    }
    check_member_identities_and_edges(members, verdicts, cert, interner)?;
    let mut endings = Vec::with_capacity(verdicts.len());
    for v in verdicts {
        let Some(ending) = match_verdict_to_proof(v, members.len(), &cert.scc.proof, rep, interner)
        else {
            return Err(TerminationVerifyError::SccBindingMismatch {
                detail: "verdict ending, fuel, or exhaust atom does not match verified certificate",
            });
        };
        endings.push(ending);
    }
    Ok(endings)
}

fn check_member_identities_and_edges(
    members: &[DefId],
    verdicts: &[&DefTerminationVerdict],
    cert: &TerminationCert,
    interner: Option<&Interner>,
) -> Result<(), TerminationVerifyError> {
    let mut local_idx: FastHashMap<DefId, u32> = FastHashMap::default();
    for (idx, (&def_id, v)) in members.iter().zip(verdicts.iter()).enumerate() {
        if v.def_id != def_id {
            return Err(TerminationVerifyError::SccBindingMismatch {
                detail: "verdict DefId disagrees with target SCC member order",
            });
        }
        if let Some(int) = interner
            && int.resolve(v.name) != Some(cert.scc.members[idx].name.as_str())
        {
            return Err(TerminationVerifyError::SccBindingMismatch {
                detail: "certificate member name disagrees with target SCC member",
            });
        }
        local_idx.insert(def_id, idx as u32);
    }
    let mut expected_edges: Vec<(u32, u32)> = Vec::new();
    for v in verdicts {
        for g in &v.size_change_graphs {
            if let (Some(&u), Some(&w)) = (local_idx.get(&g.caller), local_idx.get(&g.callee)) {
                expected_edges.push((u, w));
            }
        }
    }
    let mut actual_edges: Vec<(u32, u32)> = cert
        .scc
        .call_edges
        .iter()
        .map(|e| (e.caller, e.callee))
        .collect();
    expected_edges.sort_unstable();
    actual_edges.sort_unstable();
    if expected_edges != actual_edges {
        return Err(TerminationVerifyError::SccBindingMismatch {
            detail: "certificate intra-SCC call edges disagree with target SCC",
        });
    }
    Ok(())
}

fn match_verdict_to_proof(
    v: &DefTerminationVerdict,
    member_count: usize,
    proof: &TerminationProofWitness,
    rep: &VerifiedTerminationReport,
    interner: Option<&Interner>,
) -> Option<PublishedEndingVerdict> {
    match (&v.ending, proof, rep.grade, rep.verified_always_ends) {
        (EndingVerdict::AlwaysEnds(pk), p, Grade::Proved, true)
            if proof_kind_matches_witness(pk, p, member_count) =>
        {
            Some(PublishedEndingVerdict::AlwaysEnds {
                proof_kind: pk.clone(),
                cert_digest: rep.digest,
            })
        }
        (
            EndingVerdict::FuelBounded { fuel, exhaust_atom },
            TerminationProofWitness::FuelBounded {
                fuel: cert_fuel,
                exhaust_atom: cert_atom,
            },
            Grade::Checked,
            false,
        ) if *fuel == *cert_fuel
            && interner
                .is_none_or(|int| int.resolve(*exhaust_atom) == Some(cert_atom.as_str())) =>
        {
            Some(PublishedEndingVerdict::FuelBounded {
                fuel: *cert_fuel,
                exhaust_atom: *exhaust_atom,
                cert_digest: rep.digest,
            })
        }
        _ => None,
    }
}

fn proof_kind_matches_witness(
    kind: &TerminationProofKind,
    witness: &TerminationProofWitness,
    member_count: usize,
) -> bool {
    use TerminationProofKind as K;
    use TerminationProofWitness as W;
    match (kind, witness) {
        (K::Acyclic, W::Acyclic) => true,
        (K::StructuralDescent { param_index, .. }, W::StructuralDescent { member_param }) => {
            *param_index as u32 == *member_param
        }
        (
            K::NumericDescent {
                param_index,
                lower_bound,
                ..
            },
            W::NumericDescent {
                member_param,
                lower_bound: cert_lb,
            },
        ) => *param_index as u32 == *member_param && cert_lb <= lower_bound,
        (K::FiniteCombinator { combinator_count }, W::FiniteCombinator { sites }) => {
            sites.len() == (*combinator_count).max(1)
        }
        (K::BoundedLoop { loop_count, .. }, W::BoundedLoop { loops }) => {
            !loops.is_empty() && loops.len() >= *loop_count
        }
        (K::Lexicographic { levels }, W::LexicographicRank { levels: cl }) => {
            cl.len() == levels.len()
        }
        (
            K::ExplicitMeasure { .. },
            W::ExplicitMeasure {
                member_measures, ..
            },
        ) => member_measures.len() == member_count,
        _ => false,
    }
}

fn published_memory(raw: MemoryVerdict, rep: &VerifiedTerminationReport) -> MemoryVerdict {
    match raw {
        MemoryVerdict::StaticBytes(_) => {
            if rep.verified_preallocated
                && let Some(b) = rep.verified_static_bytes
            {
                MemoryVerdict::StaticBytes(b)
            } else {
                MemoryVerdict::Bounded
            }
        }
        other => other,
    }
}

/// Maps callable `DefId`s to existing `CompileNodeKind::Effects` nodes already
/// created by `dag_build`.
pub(crate) fn map_defs_to_existing_effects_nodes(
    dag: &CompileDag,
) -> FastHashMap<DefId, CompileNodeId> {
    let mut out = FastHashMap::default();
    for raw in 0..dag.len() {
        let nid = CompileNodeId(raw as u32);
        let Some(node) = dag.node(nid) else {
            continue;
        };
        let CompileNodeKind::Effects(_) = node.kind else {
            continue;
        };
        for &(pred, kind) in dag.incoming(nid) {
            if kind != EdgeKind::PePrecondition {
                continue;
            }
            if let Some(pnode) = dag.node(pred) {
                match pnode.kind {
                    CompileNodeKind::CheckDecl { def: Some(d), .. } | CompileNodeKind::Sig(d) => {
                        out.insert(d, nid);
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

/// Reuses an existing `Effects` node for `members` or creates a deterministic one.
pub(crate) fn ensure_scc_effects_node(
    dag: &mut CompileDag,
    scc_id: u32,
    members: &[DefId],
    existing: &FastHashMap<DefId, CompileNodeId>,
    span: Span,
) -> CompileNodeId {
    if let Some(&nid) = members.iter().find_map(|d| existing.get(d)) {
        return nid;
    }
    dag.add_node(
        CompileNodeKind::Effects(scc_id),
        format!("rec_effects#scc{scc_id}"),
        span,
    )
}

/// Publishes all checked recursive `.fold` and regular `.map` Euler-tour plans.
pub(crate) fn publish_euler_ops(
    typed: &TypedUnit,
    decl_info: &FastHashMap<DefId, DeclCertInfo>,
    def_to_scc: &FastHashMap<DefId, (u32, CompileNodeId)>,
    table: &mut RecEffectsTable,
) {
    let mut expr_owner: FastHashMap<ExprId, (u32, CompileNodeId)> = FastHashMap::default();
    for (&def_id, info) in decl_info {
        if let Some(&owner) = def_to_scc.get(&def_id) {
            for &eid in &info.expr_ids_seen {
                expr_owner.insert(eid, owner);
            }
        }
    }
    let mut ops = Vec::with_capacity(typed.rec_fold_plans().len() + typed.rec_map_plans().len());
    for (&expr, plan) in typed.rec_fold_plans() {
        let owner = expr_owner.get(&expr).copied();
        ops.push(PublishedEulerOp {
            expr,
            enclosing_scc: owner.map(|o| o.0),
            dag_effects_node: owner.map(|o| o.1),
            kind: PublishedEulerKind::RecFold {
                target_def: plan.target_def,
                scc_member_count: plan.scc_members.len(),
                parallel_independent_children: plan.parallel_independent_children,
                fused_from_map: plan.fused_from_map,
            },
            span: plan.span,
        });
    }
    for (&expr, plan) in typed.rec_map_plans() {
        let owner = expr_owner.get(&expr).copied();
        ops.push(PublishedEulerOp {
            expr,
            enclosing_scc: owner.map(|o| o.0),
            dag_effects_node: owner.map(|o| o.1),
            kind: PublishedEulerKind::RecMap {
                target_def: plan.target_def,
                is_recursive: plan.is_recursive,
                identity_preserving: plan.laws.identity_preserving,
                composed_from_map: plan.laws.composed_from_map,
                map_fold_fusion_ready: plan.laws.map_fold_fusion_ready,
            },
            span: plan.span,
        });
    }
    ops.sort_unstable_by_key(|op| op.expr.0);
    table.euler_ops = ops;
}

/// Fail-closed ZIR-bound re-verification pass over every published SCC.
pub(crate) fn reverify_sccs_against_zir_module(
    effects: &mut RecEffectsTable,
    module: &ZirModule,
    func_ids: &DenseMap<DefId, FuncId>,
    interner: &Interner,
) -> (usize, Vec<DefId>) {
    let (mut down_sccs, mut down_defs) = (0usize, Vec::new());
    let ctx_res = ZirTerminationContext::new(module, interner);
    let user_fids: FastHashSet<FuncId> = func_ids.iter().map(|(_, &fid)| fid).collect();
    let mut callees = VerifiedCalleeContext::new();
    for scc in &mut effects.sccs {
        let Some(bytes) = scc.encoded_cert.as_deref() else {
            continue;
        };
        let res = ctx_res.as_ref().map_err(Clone::clone).and_then(|ctx| {
            let fs = scc
                .members
                .iter()
                .map(|&d| func_ids.get(d).copied())
                .collect::<Option<Vec<_>>>()
                .ok_or(TerminationVerifyError::ZirBindingMismatch {
                    detail: "SCC member DefId not lowered in ZIR module",
                })?;
            let cert = decode_termination_cert(bytes)?;
            let rep = ctx.verify_cert_for_funcs(&cert, &fs, &callees, &user_fids)?;
            Ok((fs, rep))
        });
        match res {
            Ok((fs, rep)) => {
                let info = VerifiedCalleeInfo {
                    is_proved_total: rep.verified_always_ends,
                    static_bytes: rep.verified_static_bytes,
                };
                fs.into_iter()
                    .for_each(|fid| callees.insert_func(fid, info));
            }
            Err(err) => {
                down_defs.extend(scc.members.iter().copied());
                crate::rec_effects::downgrade_scc_for_zir_failure(&mut effects.defs, scc, err);
                down_sccs += 1;
            }
        }
    }
    (down_sccs, down_defs)
}
