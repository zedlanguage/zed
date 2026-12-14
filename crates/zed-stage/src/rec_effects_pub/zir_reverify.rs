//! Fail-closed ZIR-bound re-verification of published SCCs and `O(V + E)`
//! uncertified-caller parameter-bound violation downgrading (`R4-R4-U4`).

use zed_ds::DenseMap;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_verify::{
    TerminationVerifyError, VerifiedCalleeContext, ZirTerminationContext, decode_termination_cert,
};
use zed_zir::{FuncId, ZirModule};

use crate::rec_effects::RecEffectsTable;

/// Fail-closed ZIR-bound re-verification pass over every published SCC, plus an
/// `O(V + E)` scan downgrading any certified callee (and transitive dependents)
/// whose proof-used parameter bounds are violated by an uncertified caller (`R4-R4-U4`).
pub(crate) fn reverify_sccs_against_zir_module(
    effects: &mut RecEffectsTable,
    module: &ZirModule,
    func_ids: &DenseMap<DefId, FuncId>,
    interner: &Interner,
) -> (usize, Vec<DefId>) {
    let (mut down_sccs, mut down_defs) = (0usize, Vec::new());
    let ctx_res = ZirTerminationContext::new(module, interner);
    let user_fids: FastHashSet<FuncId> = func_ids.iter().map(|(_, &fid)| fid).collect();
    let (mut callees, mut certified_fids) = (VerifiedCalleeContext::new(), FastHashSet::default());
    for scc in &mut effects.sccs {
        let Some(bytes) = scc.encoded_cert.as_deref() else {
            continue;
        };
        if scc.members.iter().all(|&d| func_ids.get(d).is_none()) {
            continue;
        }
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
            ctx.verify_cert_for_funcs_and_record(&cert, &fs, &mut callees, &user_fids)?;
            Ok(fs)
        });
        match res {
            Ok(fs) => certified_fids.extend(fs),
            Err(err) => {
                down_defs.extend(scc.members.iter().copied());
                crate::rec_effects::downgrade_scc_for_zir_failure(&mut effects.defs, scc, err);
                down_sccs += 1;
            }
        }
    }
    if let Ok(ctx) = &ctx_res {
        let violated = ctx.find_uncertified_caller_bound_violations(&certified_fids, &callees);
        if !violated.is_empty() {
            downgrade_violated_callees(
                effects,
                func_ids,
                interner,
                &violated,
                &mut down_sccs,
                &mut down_defs,
            );
        }
    }
    (down_sccs, down_defs)
}

fn downgrade_violated_callees(
    effects: &mut RecEffectsTable,
    func_ids: &DenseMap<DefId, FuncId>,
    interner: &Interner,
    violated: &FastHashSet<FuncId>,
    down_sccs: &mut usize,
    down_defs: &mut Vec<DefId>,
) {
    let mut bad_names: FastHashSet<String> = FastHashSet::default();
    let err = TerminationVerifyError::ZirBindingMismatch {
        detail: "uncertified caller argument does not satisfy callee's proved parameter bounds",
    };
    for scc in &mut effects.sccs {
        if scc.encoded_cert.is_none() {
            continue;
        }
        let hit = scc
            .members
            .iter()
            .any(|&d| func_ids.get(d).is_some_and(|fid| violated.contains(fid)))
            || scc.cert.as_ref().is_some_and(|c| {
                c.scc.members.iter().any(|m| {
                    m.external_callees
                        .iter()
                        .any(|e| e.is_proved_total && bad_names.contains(&e.name))
                })
            });
        if !hit {
            continue;
        }
        for &d in &scc.members {
            if let Some(name) = effects.defs.get(&d).and_then(|e| interner.resolve(e.name)) {
                bad_names.insert(name.to_owned());
            }
        }
        down_defs.extend(scc.members.iter().copied());
        crate::rec_effects::downgrade_scc_for_zir_failure(&mut effects.defs, scc, err.clone());
        *down_sccs += 1;
    }
}

#[cfg(test)]
mod tests {
    use zed_ds::DenseMap;
    use zed_intern::Interner;
    use zed_resolve::DefId;
    use zed_zir::{FuncId, ModuleBuilder};

    use super::reverify_sccs_against_zir_module;
    use crate::CompileNodeId;
    use crate::rec_effects::{RecEffectsTable, VerifiedSccEffects};

    #[test]
    fn reverify_downgrades_partially_lowered_scc() {
        let interner = Interner::new();
        let module = ModuleBuilder::new().finish();
        let mut func_ids: DenseMap<DefId, FuncId> = DenseMap::new();
        let _ = func_ids.insert(DefId(0), FuncId(0));
        let mut effects = RecEffectsTable {
            sccs: vec![VerifiedSccEffects {
                scc_id: 0,
                dag_node: CompileNodeId(0),
                members: vec![DefId(0), DefId(1)],
                cert: None,
                encoded_cert: Some(vec![1]),
                report: None,
                verify_error: None,
            }],
            ..RecEffectsTable::default()
        };
        let (down_sccs, down_defs) =
            reverify_sccs_against_zir_module(&mut effects, &module, &func_ids, &interner);
        assert_eq!(down_sccs, 1);
        assert_eq!(down_defs, vec![DefId(0), DefId(1)]);
        assert!(effects.sccs[0].verify_error.is_some());
    }

    #[test]
    fn reverify_skips_unlowered_scc_and_downgrade_cascades() {
        use super::downgrade_violated_callees;
        use crate::rec_effects::{CompiledRecEffect, PublishedEndingVerdict};
        use zed_check::{CallBound, MemoryVerdict, TerminationProofKind};
        use zed_hash::FastHashSet;
        use zed_verify::{
            ExternalCalleeObligation, TerminationCert, TerminationMemberSpec,
            TerminationProofWitness, TerminationSccCert,
        };
        let mut interner = Interner::new();
        let f0_sym = interner.intern("callee_fn");
        let f1_sym = interner.intern("caller_fn");
        let module = ModuleBuilder::new().finish();
        let mut func_ids: DenseMap<DefId, FuncId> = DenseMap::new();
        let _ = func_ids.insert(DefId(0), FuncId(0));
        let _ = func_ids.insert(DefId(1), FuncId(1));

        let mut skip_eff = RecEffectsTable {
            sccs: vec![VerifiedSccEffects {
                scc_id: 0,
                dag_node: CompileNodeId(0),
                members: vec![DefId(9)],
                cert: None,
                encoded_cert: Some(vec![1]),
                report: None,
                verify_error: None,
            }],
            ..RecEffectsTable::default()
        };
        let (ds, dd) =
            reverify_sccs_against_zir_module(&mut skip_eff, &module, &func_ids, &interner);
        assert_eq!((ds, dd.len()), (0, 0));

        let dep_cert = TerminationCert::new(TerminationSccCert {
            scc_id: 1,
            members: vec![TerminationMemberSpec {
                name: "caller_fn".to_owned(),
                param_count: 1,
                own_frame_bytes: 16,
                has_heap_alloc: false,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: vec![ExternalCalleeObligation {
                    name: "callee_fn".to_owned(),
                    is_proved_total: true,
                    static_bytes: Some(16),
                }],
            }],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: Some(16),
        });
        let mk_eff = |def_id, name, scc_id| CompiledRecEffect {
            def_id,
            name,
            scc_id,
            dag_effects_node: CompileNodeId(scc_id),
            ending: PublishedEndingVerdict::AlwaysEnds {
                proof_kind: TerminationProofKind::Acyclic,
                cert_digest: zed_hash::Digest::ZERO,
            },
            call_bound: CallBound::Constant,
            memory: MemoryVerdict::StaticBytes(16),
            cert_digest: None,
            verified_report: None,
        };
        let mut effects = RecEffectsTable::default();
        effects.defs.insert(DefId(0), mk_eff(DefId(0), f0_sym, 0));
        effects.defs.insert(DefId(1), mk_eff(DefId(1), f1_sym, 1));
        effects.sccs = vec![
            VerifiedSccEffects {
                scc_id: 0,
                dag_node: CompileNodeId(0),
                members: vec![DefId(0)],
                cert: None,
                encoded_cert: Some(vec![1]),
                report: None,
                verify_error: None,
            },
            VerifiedSccEffects {
                scc_id: 1,
                dag_node: CompileNodeId(1),
                members: vec![DefId(1)],
                cert: Some(dep_cert),
                encoded_cert: Some(vec![2]),
                report: None,
                verify_error: None,
            },
            VerifiedSccEffects {
                scc_id: 2,
                dag_node: CompileNodeId(2),
                members: vec![DefId(2)],
                cert: None,
                encoded_cert: None,
                report: None,
                verify_error: None,
            },
            VerifiedSccEffects {
                scc_id: 3,
                dag_node: CompileNodeId(3),
                members: vec![DefId(3)],
                cert: None,
                encoded_cert: Some(vec![3]),
                report: None,
                verify_error: None,
            },
        ];
        let mut violated = FastHashSet::default();
        violated.insert(FuncId(0));
        let (mut down_sccs, mut down_defs) = (0usize, Vec::new());
        downgrade_violated_callees(
            &mut effects,
            &func_ids,
            &interner,
            &violated,
            &mut down_sccs,
            &mut down_defs,
        );
        assert_eq!(down_sccs, 2);
        assert_eq!(down_defs, vec![DefId(0), DefId(1)]);
    }
}
