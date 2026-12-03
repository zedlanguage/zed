//! Fail-closed `zed-verify` replay, SCC binding validation, `CompileDag`
//! `Effects` wiring, and Euler-tour `.fold`/`.map` publication helpers for
//! [`crate::rec_effects`].

use zed_check::{
    CallBound, DefTerminationVerdict, EndingVerdict, MemoryVerdict, TerminationProofKind, TypedUnit,
};
use zed_hash::FastHashMap;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_verify::{
    Grade, TerminationCert, TerminationProofWitness, TerminationVerifyError,
    VerifiedTerminationReport, decode_termination_cert, encode_termination_cert,
    verify_termination_cert,
};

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
    ) {
        let (mut encoded_cert, mut report, mut verify_error) =
            verify_cert_fail_closed(cert.as_ref());
        let bound = match (cert.as_ref(), report.as_ref()) {
            (Some(c), Some(rep)) => match bind_verified_endings(scc_id, &members, verdicts, c, rep)
            {
                Ok(endings) => Some(endings),
                Err(err) => {
                    encoded_cert = None;
                    report = None;
                    verify_error = Some(err);
                    None
                }
            },
            _ => None,
        };

        for (idx, (&def_id, v)) in members.iter().zip(verdicts.iter()).enumerate() {
            let (ending, call_bound, memory) = match (&bound, report.as_ref()) {
                (Some(endings), Some(rep)) => {
                    let mem = published_memory(v.memory, rep);
                    (endings[idx].clone(), v.call_bound, mem)
                }
                _ => {
                    let reason = match &v.ending {
                        EndingVerdict::Unproved(w) => Some(w.reason),
                        _ => None,
                    };
                    (
                        PublishedEndingVerdict::Unproved {
                            reason,
                            verify_error: verify_error.clone(),
                        },
                        CallBound::Unbounded,
                        MemoryVerdict::Unbounded,
                    )
                }
            };
            let proved_total = matches!(
                ending,
                PublishedEndingVerdict::AlwaysEnds { .. }
                    | PublishedEndingVerdict::FuelBounded { .. }
            );
            let static_b = match memory {
                MemoryVerdict::StaticBytes(b) => Some(b),
                _ => None,
            };
            self.verified_callees
                .insert(def_id, (proved_total, static_b));
            self.def_to_scc.insert(def_id, (scc_id, dag_node));

            self.table.defs.insert(
                def_id,
                CompiledRecEffect {
                    def_id,
                    name: v.name,
                    scc_id,
                    dag_effects_node: dag_node,
                    ending,
                    call_bound,
                    memory,
                    cert_digest: report.as_ref().map(|r| r.digest),
                    verified_report: report.clone(),
                },
            );
            self.table.def_order.push(def_id);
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
    if rep.member_count != members.len() {
        return Err(TerminationVerifyError::SccBindingMismatch {
            detail: "certificate member_count does not match target SCC",
        });
    }
    let mut endings = Vec::with_capacity(verdicts.len());
    for v in verdicts {
        let Some(ending) = match_verdict_to_proof(v, &cert.scc.proof, rep) else {
            return Err(TerminationVerifyError::SccBindingMismatch {
                detail: "verdict ending or fuel does not match verified certificate proof",
            });
        };
        endings.push(ending);
    }
    Ok(endings)
}

fn match_verdict_to_proof(
    v: &DefTerminationVerdict,
    proof: &TerminationProofWitness,
    rep: &VerifiedTerminationReport,
) -> Option<PublishedEndingVerdict> {
    match (&v.ending, proof, rep.grade, rep.verified_always_ends) {
        (EndingVerdict::AlwaysEnds(pk), p, Grade::Proved, true)
            if proof_kind_matches_witness(pk, p) =>
        {
            Some(PublishedEndingVerdict::AlwaysEnds {
                proof_kind: pk.clone(),
                cert_digest: rep.digest,
            })
        }
        (
            EndingVerdict::FuelBounded { fuel, exhaust_atom },
            TerminationProofWitness::FuelBounded {
                fuel: cert_fuel, ..
            },
            Grade::Checked,
            false,
        ) if *fuel == *cert_fuel => Some(PublishedEndingVerdict::FuelBounded {
            fuel: *cert_fuel,
            exhaust_atom: *exhaust_atom,
            cert_digest: rep.digest,
        }),
        _ => None,
    }
}

fn proof_kind_matches_witness(
    kind: &TerminationProofKind,
    witness: &TerminationProofWitness,
) -> bool {
    matches!(
        (kind, witness),
        (
            TerminationProofKind::Acyclic,
            TerminationProofWitness::Acyclic
        ) | (
            TerminationProofKind::StructuralDescent { .. },
            TerminationProofWitness::StructuralDescent { .. }
        ) | (
            TerminationProofKind::NumericDescent { .. },
            TerminationProofWitness::NumericDescent { .. }
        ) | (
            TerminationProofKind::FiniteCombinator { .. },
            TerminationProofWitness::FiniteCombinator { .. }
        ) | (
            TerminationProofKind::BoundedLoop { .. },
            TerminationProofWitness::BoundedLoop { .. }
        ) | (
            TerminationProofKind::Lexicographic { .. },
            TerminationProofWitness::LexicographicRank { .. }
        ) | (
            TerminationProofKind::ExplicitMeasure { .. },
            TerminationProofWitness::ExplicitMeasure { .. }
        )
    )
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
