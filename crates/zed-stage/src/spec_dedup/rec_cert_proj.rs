//! Projection and independent `zed-verify` replay of [`TerminationCert`]s
//! for specialized recursive SCCs (`crate::spec_dedup::rec_cert`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_verify::{
    LexLevelSpec, SlotNumericWitness, TermCallEdge, TermSizeEdge, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, VerifiedCalleeContext,
    ZirTerminationContext, decode_termination_cert, encode_termination_cert,
};
use zed_zir::{FuncId, ZirModule};

use crate::rec_effects::VerifiedSccEffects;
use crate::spec_dedup::SpecDedupEntry;
use crate::spec_dedup::rec_cert::walk_direct_callees;

type SccMapping = (Vec<usize>, FastHashMap<u32, u32>, Vec<Vec<Option<u32>>>);
type ProjectedMembers = (Vec<TerminationMemberSpec>, FastHashMap<(u32, u32), usize>);

#[expect(
    clippy::too_many_arguments,
    reason = "SCC cert projection threads module, verifier ctx, callees, SCC metadata, and interner"
)]
pub(crate) fn try_certify_spec_scc(
    final_mod: &ZirModule,
    zctx: &ZirTerminationContext<'_>,
    callees: &mut VerifiedCalleeContext,
    user_fids: &FastHashSet<FuncId>,
    comp: &[FuncId],
    shared_by_fid: &FastHashMap<FuncId, &SpecDedupEntry>,
    verified_by_def: &FastHashMap<DefId, usize>,
    src_sccs: &[VerifiedSccEffects],
    new_scc_id: u32,
    interner: &Interner,
) -> Option<VerifiedSccEffects> {
    let entries: Vec<&SpecDedupEntry> = comp
        .iter()
        .map(|fid| shared_by_fid.get(fid).copied())
        .collect::<Option<Vec<_>>>()?;
    let src_scc_idx = *verified_by_def.get(&entries[0].source_def)?;
    let same_scc = entries
        .iter()
        .all(|e| verified_by_def.get(&e.source_def).copied() == Some(src_scc_idx));
    let src_scc = same_scc.then_some(&src_sccs[src_scc_idx])?;
    let src_cert = src_scc.cert.as_ref()?;
    let (src_pos, new_pos, param_remaps) = build_scc_mapping(&entries, src_scc, src_cert)?;
    let proof = project_proof(&src_cert.scc.proof, &src_pos, &param_remaps)?;
    let (members, intra_counts) = build_projected_members(
        final_mod,
        comp,
        &entries,
        &src_pos,
        &src_cert.scc.members,
        interner,
    )?;
    let call_edges = project_call_edges(
        &src_cert.scc.call_edges,
        &new_pos,
        &param_remaps,
        &intra_counts,
    )?;

    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: new_scc_id,
        members,
        call_edges,
        proof,
        claim_preallocated: src_cert.scc.claim_preallocated,
        claimed_static_bytes: src_cert.scc.claimed_static_bytes,
    });
    let encoded = encode_termination_cert(&cert);
    let decoded = decode_termination_cert(&encoded).ok()?;
    let report = zctx
        .verify_cert_for_funcs_and_record(&decoded, comp, callees, user_fids)
        .ok()?;
    Some(VerifiedSccEffects {
        scc_id: new_scc_id,
        dag_node: src_scc.dag_node,
        members: Vec::new(),
        cert: Some(decoded),
        encoded_cert: Some(encoded),
        report: Some(report),
        verify_error: None,
    })
}

fn build_scc_mapping(
    entries: &[&SpecDedupEntry],
    src_scc: &VerifiedSccEffects,
    src_cert: &TerminationCert,
) -> Option<SccMapping> {
    let src_pos_by_def: FastHashMap<DefId, usize> = src_scc
        .members
        .iter()
        .enumerate()
        .map(|(i, &d)| (d, i))
        .collect();
    let mut src_pos_of_new = Vec::with_capacity(entries.len());
    let mut new_pos_of_src = FastHashMap::default();
    let mut param_remaps = Vec::with_capacity(entries.len());
    for (new_idx, entry) in entries.iter().enumerate() {
        let src_pos = *src_pos_by_def.get(&entry.source_def)?;
        let src_u32 = u32::try_from(src_pos).unwrap_or(u32::MAX);
        let new_u32 = u32::try_from(new_idx).unwrap_or(u32::MAX);
        if new_pos_of_src.insert(src_u32, new_u32).is_some() {
            return None;
        }
        let src_m = src_cert.scc.members.get(src_pos)?;
        src_pos_of_new.push(src_pos);
        let old_arity = src_m.param_count as usize;
        let mut remap = vec![None; old_arity];
        for (new_p, &old_p) in entry.surviving_params.iter().enumerate() {
            if let Some(slot) = remap.get_mut(old_p) {
                *slot = Some(u32::try_from(new_p).unwrap_or(u32::MAX));
            }
        }
        param_remaps.push(remap);
    }
    Some((src_pos_of_new, new_pos_of_src, param_remaps))
}

fn project_proof(
    proof: &TerminationProofWitness,
    src_pos_of_new: &[usize],
    param_remaps: &[Vec<Option<u32>>],
) -> Option<TerminationProofWitness> {
    match proof {
        TerminationProofWitness::StructuralDescent { member_param } => {
            Some(TerminationProofWitness::StructuralDescent {
                member_param: remap_param(param_remaps.first()?, *member_param)?,
            })
        }
        TerminationProofWitness::NumericDescent {
            member_param,
            lower_bound,
        } => Some(TerminationProofWitness::NumericDescent {
            member_param: remap_param(param_remaps.first()?, *member_param)?,
            lower_bound: lower_bound.clone(),
        }),
        TerminationProofWitness::LexicographicRank { levels } => {
            let mut projected = Vec::with_capacity(levels.len());
            for level in levels {
                let LexLevelSpec::ParamTuple { slots } = level else {
                    return None;
                };
                let mut new_slots = Vec::with_capacity(src_pos_of_new.len());
                for (new_idx, &src_pos) in src_pos_of_new.iter().enumerate() {
                    let remapped = match *slots.get(src_pos)? {
                        Some(old_p) => Some(remap_param(&param_remaps[new_idx], old_p)?),
                        None => None,
                    };
                    new_slots.push(remapped);
                }
                projected.push(LexLevelSpec::ParamTuple { slots: new_slots });
            }
            Some(TerminationProofWitness::LexicographicRank { levels: projected })
        }
        _ => None,
    }
}

fn remap_param(remap: &[Option<u32>], old_p: u32) -> Option<u32> {
    remap.get(old_p as usize).copied().flatten()
}

fn build_projected_members(
    final_mod: &ZirModule,
    comp: &[FuncId],
    entries: &[&SpecDedupEntry],
    src_pos_of_new: &[usize],
    src_members: &[TerminationMemberSpec],
    interner: &Interner,
) -> Option<ProjectedMembers> {
    let mut comp_pos: FastHashMap<FuncId, u32> = FastHashMap::default();
    for (i, &fid) in comp.iter().enumerate() {
        comp_pos.insert(fid, u32::try_from(i).unwrap_or(u32::MAX));
    }
    let mut members = Vec::with_capacity(comp.len());
    let mut intra_counts: FastHashMap<(u32, u32), usize> = FastHashMap::default();
    for (new_idx, (&fid, entry)) in comp.iter().zip(entries.iter()).enumerate() {
        let new_u = u32::try_from(new_idx).unwrap_or(u32::MAX);
        let func = final_mod.funcs.get(fid)?;
        let name = interner.resolve(func.name)?.to_owned();
        let src_m = &src_members[src_pos_of_new[new_idx]];
        let mut ext_names: FastHashSet<&str> = FastHashSet::default();
        walk_direct_callees(final_mod, func.body, |dst| {
            if let Some(&callee_pos) = comp_pos.get(&dst) {
                *intra_counts.entry((new_u, callee_pos)).or_insert(0) += 1;
            } else if let Some(ext) = final_mod
                .funcs
                .get(dst)
                .and_then(|f| interner.resolve(f.name))
            {
                ext_names.insert(ext);
            }
        });
        let external_callees = src_m
            .external_callees
            .iter()
            .filter(|ext| ext_names.contains(ext.name.as_str()))
            .cloned()
            .collect();
        members.push(TerminationMemberSpec {
            name,
            param_count: u32::try_from(entry.surviving_params.len()).unwrap_or(u32::MAX),
            own_frame_bytes: src_m.own_frame_bytes,
            has_heap_alloc: src_m.has_heap_alloc,
            has_combinator_alloc: src_m.has_combinator_alloc,
            has_negative_mu_call: src_m.has_negative_mu_call,
            has_indirect_call: src_m.has_indirect_call,
            external_callees,
        });
    }
    Some((members, intra_counts))
}

fn project_call_edges(
    src_edges: &[TermCallEdge],
    new_pos_of_src: &FastHashMap<u32, u32>,
    param_remaps: &[Vec<Option<u32>>],
    intra_counts: &FastHashMap<(u32, u32), usize>,
) -> Option<Vec<TermCallEdge>> {
    let mut by_pair: FastHashMap<(u32, u32), Vec<TermCallEdge>> = FastHashMap::default();
    for edge in src_edges {
        let (Some(&new_caller), Some(&new_callee)) = (
            new_pos_of_src.get(&edge.caller),
            new_pos_of_src.get(&edge.callee),
        ) else {
            continue;
        };
        let src_rm = &param_remaps[new_caller as usize];
        let dst_rm = &param_remaps[new_callee as usize];
        let edges: Vec<TermSizeEdge> = edge
            .edges
            .iter()
            .filter_map(|se| {
                Some(TermSizeEdge {
                    src_param: remap_param(src_rm, se.src_param)?,
                    dst_param: remap_param(dst_rm, se.dst_param)?,
                    rel: se.rel,
                    origin: se.origin,
                })
            })
            .collect();
        let numeric_witnesses: Vec<SlotNumericWitness> = edge
            .numeric_witnesses
            .iter()
            .filter_map(|nw| {
                Some(SlotNumericWitness {
                    src_param: remap_param(src_rm, nw.src_param)?,
                    dst_param: remap_param(dst_rm, nw.dst_param)?,
                    witness: nw.witness.clone(),
                })
            })
            .collect();
        by_pair
            .entry((new_caller, new_callee))
            .or_default()
            .push(TermCallEdge {
                caller: new_caller,
                callee: new_callee,
                edges,
                is_tail_call: edge.is_tail_call,
                numeric_witnesses,
            });
    }

    let mut pairs: Vec<((u32, u32), usize)> = intra_counts.iter().map(|(&k, &v)| (k, v)).collect();
    pairs.sort_unstable_by_key(|&(k, _)| k);
    let mut out = Vec::new();
    for (pair, needed) in pairs {
        let cands = by_pair.get(&pair).filter(|c| c.len() >= needed)?;
        out.extend(cands.iter().take(needed).cloned());
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use zed_check::effects::{ExternalEffects, FactSummary};
    use zed_hash::Digest;
    use zed_num::Int;
    use zed_span::Span;
    use zed_verify::{
        ExternalCalleeObligation, FarkasCert, LinearObligationWitness, LinearProblem,
        NumericEdgeWitness, TermEdgeOrigin, TermSizeRel,
    };
    use zed_zir::{ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec};

    use crate::dag::CompileNodeId;
    use crate::spec_dedup::{CanonicalSpecHash, CanonicalSpecId};

    use super::*;

    fn mk_entry(def: DefId, surviving_params: Vec<usize>) -> SpecDedupEntry {
        let (z, empty) = (Digest::ZERO, Vec::new());
        SpecDedupEntry {
            id: CanonicalSpecId::Shared(0),
            hash: CanonicalSpecHash(z),
            fact_digest: z,
            source_def: def,
            zir_func: Some(FuncId(0)),
            surviving_params,
            effects: ExternalEffects::PURE,
            facts: FactSummary::empty(),
            is_cryptosafe: false,
            is_sanitizer: false,
            merged_keys: empty,
            merged_clones: Vec::new(),
        }
    }

    fn mk_member(
        name: &str,
        param_count: u32,
        ext: Vec<ExternalCalleeObligation>,
    ) -> TerminationMemberSpec {
        TerminationMemberSpec {
            name: name.to_owned(),
            param_count,
            own_frame_bytes: 0,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: ext,
        }
    }

    fn mk_scc(cert: Option<TerminationCert>) -> VerifiedSccEffects {
        VerifiedSccEffects {
            scc_id: 0,
            dag_node: CompileNodeId(0),
            members: vec![DefId(0)],
            cert,
            encoded_cert: None,
            report: None,
            verify_error: None,
        }
    }

    fn mk_cert(members: Vec<TerminationMemberSpec>) -> TerminationCert {
        TerminationCert::new(TerminationSccCert {
            scc_id: 0,
            members,
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        })
    }

    fn dummy_witness() -> NumericEdgeWitness {
        let obs = LinearObligationWitness {
            problem: LinearProblem {
                domains: Vec::new(),
                premises: Vec::new(),
                goal: None,
            },
            cert: FarkasCert { steps: Vec::new() },
        };
        NumericEdgeWitness::WeakNonIncrease {
            lower_bound: Int::zero(),
            floor: obs.clone(),
            non_increase: obs,
        }
    }

    #[test]
    fn project_proof_mapping_and_edges_fail_closed() {
        let remaps = vec![vec![None, Some(0)], vec![Some(0)]];
        let s_drop = TerminationProofWitness::StructuralDescent { member_param: 0 };
        let n_drop = TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        };
        let lex = |levels| TerminationProofWitness::LexicographicRank { levels };
        let swap = lex(vec![LexLevelSpec::SwapSum {
            member_idx: 0,
            param_a: 0,
            param_b: 1,
        }]);
        let l_drop = lex(vec![LexLevelSpec::ParamTuple {
            slots: vec![Some(0), Some(0)],
        }]);
        let l_short = lex(vec![LexLevelSpec::ParamTuple { slots: Vec::new() }]);
        let l_ok = lex(vec![LexLevelSpec::ParamTuple {
            slots: vec![Some(1), None],
        }]);
        for (p, sp, rm) in [
            (&swap, &[0usize][..], &remaps[..]),
            (&s_drop, &[0], &remaps),
            (&s_drop, &[0], &[]),
            (&n_drop, &[0], &remaps),
            (&n_drop, &[0], &[]),
            (&l_drop, &[0, 1], &remaps),
            (&l_short, &[0], &remaps),
        ] {
            assert!(project_proof(p, sp, rm).is_none());
        }
        assert!(project_proof(&l_ok, &[0, 1], &remaps).is_some());

        let (e0, e9) = (mk_entry(DefId(0), vec![1, 5]), mk_entry(DefId(9), vec![1]));
        let cert = mk_cert(vec![mk_member("f", 2, Vec::new())]);
        let vscc = mk_scc(Some(cert.clone()));
        assert!(build_scc_mapping(&[&e0, &e0], &vscc, &cert).is_none());
        assert!(build_scc_mapping(&[&e9], &vscc, &cert).is_none());
        assert!(build_scc_mapping(&[&e0], &vscc, &mk_cert(Vec::new())).is_none());
        assert!(build_scc_mapping(&[&e0], &vscc, &cert).is_some());

        let intra: FastHashMap<(u32, u32), usize> = [((0, 0), 2)].into_iter().collect();
        let new_pos: FastHashMap<u32, u32> = [(0, 0)].into_iter().collect();
        let se = |s, d| TermSizeEdge {
            src_param: s,
            dst_param: d,
            rel: TermSizeRel::Strict,
            origin: TermEdgeOrigin::NumericDiff,
        };
        let nw = |s, d| SlotNumericWitness {
            src_param: s,
            dst_param: d,
            witness: dummy_witness(),
        };
        let edges = [
            TermCallEdge {
                caller: 9,
                callee: 9,
                edges: Vec::new(),
                is_tail_call: false,
                numeric_witnesses: Vec::new(),
            },
            TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![se(0, 0), se(1, 0)],
                is_tail_call: false,
                numeric_witnesses: vec![nw(0, 1), nw(1, 0)],
            },
        ];
        assert!(project_call_edges(&edges, &new_pos, &remaps, &intra).is_none());
    }

    #[test]
    fn try_certify_and_projected_members_handle_guards_and_external_callees() {
        let mut interner = Interner::new();
        let (f_sym, ext_sym) = (interner.intern("f"), interner.intern("ext"));
        let (sp, ps) = (Span::synthetic(), [ParamSpec::new(EdgeFact::default())]);
        let mut mb = ModuleBuilder::new();
        if let Ok((f0, b0, p0)) = mb.begin_function(f_sym, &ps, true, sp)
            && let Ok((f1, b1, p1)) = mb.begin_function(ext_sym, &ps, false, sp)
            && let Ok((_, outs)) = mb.emit_apply(
                b0,
                ApplyTarget::Direct(f1),
                &[p0[0]],
                &[EdgeFact::default()],
                sp,
            )
        {
            let _ = mb.set_region_results(b0, &outs);
            let _ = mb.set_region_results(b1, &[p1[0]]);
            let module = mb.finish();
            let (e0, e1) = (mk_entry(DefId(0), vec![0]), mk_entry(DefId(1), vec![0]));
            let ext = ExternalCalleeObligation {
                name: "ext".to_owned(),
                is_proved_total: true,
                static_bytes: Some(0),
            };
            let src_m = mk_member("f", 1, vec![ext]);
            let ms = std::slice::from_ref(&src_m);
            let proj = build_projected_members(&module, &[f0], &[&e0], &[0], ms, &interner);
            assert_eq!(proj.map(|(m, _)| m[0].external_callees.len()), Some(1));
            let b0 = build_projected_members(&module, &[FuncId(9)], &[&e0], &[0], ms, &interner);
            let b1 = build_projected_members(&module, &[f0], &[&e0], &[0], ms, &Interner::new());
            assert!(b0.is_none() && b1.is_none());

            let sccs = [mk_scc(None), mk_scc(None)];
            if let Ok(zctx) = ZirTerminationContext::new(&module, &interner) {
                let (mut cs, uf) = (VerifiedCalleeContext::default(), [f0].into_iter().collect());
                let (mut sbf, mut vbd) = (FastHashMap::default(), FastHashMap::default());
                let run = |comp: &[FuncId],
                           s: &FastHashMap<FuncId, &SpecDedupEntry>,
                           v: &FastHashMap<DefId, usize>,
                           c: &mut VerifiedCalleeContext| {
                    try_certify_spec_scc(&module, &zctx, c, &uf, comp, s, v, &sccs, 2, &interner)
                };
                assert!(run(&[f0], &sbf, &vbd, &mut cs).is_none());
                sbf.insert(f0, &e0);
                assert!(run(&[f0], &sbf, &vbd, &mut cs).is_none());
                vbd.insert(DefId(0), 0);
                assert!(run(&[f0], &sbf, &vbd, &mut cs).is_none());
                sbf.insert(f1, &e1);
                vbd.insert(DefId(1), 1);
                assert!(run(&[f0, f1], &sbf, &vbd, &mut cs).is_none());
            }
        }
    }
}
