//! Proof-grade model conformance checking, partial-arrow intersection checks,
//! and iterative `O(V + E)` batch topological ordering with cycle detection.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_types::{TypeArena, is_subtype};

use super::error::TheoryError;
use super::model::{
    ArrowRequirement, CallerProofBoundary, CarrierAxiomStatus, ConformanceReport, ExpandedTheory,
    ModelConformanceKey, ModelDecl, ModelLawProof, ModelOpImpl, TheoryDecl, TheoryEvidenceGrade,
    TheoryId,
};
use super::registry::sym_str;

pub(super) fn check_model_conformance_impl(
    expanded: &[ExpandedTheory],
    cache: &mut FastHashMap<Digest, ConformanceReport>,
    theory_id: TheoryId,
    model: &ModelDecl,
    type_arena: &TypeArena,
    interner: &Interner,
) -> Result<ConformanceReport, Vec<TheoryError>> {
    let Some(theory) = expanded.get(theory_id.index()) else {
        return Err(vec![TheoryError::UnknownBaseTheory {
            theory: sym_str(interner, model.name).to_owned(),
            base: theory_id,
            span: model.span,
        }]);
    };
    let cache_key = ModelConformanceKey {
        model_impl_digest: model.impl_digest,
        theory_interface_digest: theory.interface_digest,
        type_args_digest: carrier_args_digest(model.carrier_name, interner),
        law_proofs_digest: compute_law_proofs_digest(&model.law_proofs, interner),
    };
    let key_digest = cache_key.key_digest();
    if let Some(mut cached) = cache.get(&key_digest).copied() {
        cached.cache_hit = true;
        return Ok(cached);
    }

    let mut errs = Vec::new();
    let tname = sym_str(interner, theory.name);
    let mname = sym_str(interner, model.name);
    check_carrier_axioms(theory, model, tname, mname, &mut errs);
    check_model_ops(theory, model, type_arena, interner, tname, mname, &mut errs);
    check_model_erased_preds(theory, model, interner, tname, mname, &mut errs);
    let min_law_grade = check_model_laws(theory, model, interner, tname, mname, &mut errs);
    if !errs.is_empty() {
        return Err(errs);
    }
    let report = ConformanceReport {
        theory: theory_id,
        caller_boundary: CallerProofBoundary {
            theory_interface_digest: theory.interface_digest,
        },
        model_cache_key_digest: key_digest,
        verified_ops: theory.ops.len(),
        verified_erased_preds: theory.erased_predicates.len(),
        verified_laws: theory.laws.len(),
        min_law_grade,
        cache_hit: false,
    };
    cache.insert(key_digest, report);
    Ok(report)
}

fn check_carrier_axioms(
    theory: &ExpandedTheory,
    model: &ModelDecl,
    tname: &str,
    mname: &str,
    errs: &mut Vec<TheoryError>,
) {
    for status in &model.carrier_axioms {
        if let CarrierAxiomStatus::Refuted { property, witness } = status {
            errs.push(TheoryError::UnprovedLaw {
                model: mname.to_owned(),
                theory: tname.to_owned(),
                law: property.clone(),
                detail: format!(
                    "carrier refutes axiom `{property}` (witness: {witness}); cannot satisfy `{tname}`{}",
                    if theory.has_inv_op {
                        " (theories with `inv` forbid refuted carrier axioms)"
                    } else {
                        ""
                    }
                ),
                span: model.span,
            });
        }
    }
}

fn check_model_ops(
    theory: &ExpandedTheory,
    model: &ModelDecl,
    type_arena: &TypeArena,
    interner: &Interner,
    tname: &str,
    mname: &str,
    errs: &mut Vec<TheoryError>,
) {
    let prov_map: FastHashMap<SymId, &ModelOpImpl> =
        model.ops.iter().map(|o| (o.name, o)).collect();
    for req in &theory.ops {
        let oname = sym_str(interner, req.name);
        let Some(got) = prov_map.get(&req.name) else {
            errs.push(TheoryError::MissingMember {
                model: mname.to_owned(),
                theory: tname.to_owned(),
                kind: "operation",
                member: oname.to_owned(),
                span: model.span,
            });
            continue;
        };
        for (arm_idx, req_arm) in req.arrows.iter().enumerate() {
            let satisfied = got
                .arrows
                .iter()
                .any(|got_arm| arrow_satisfies(type_arena, got_arm, req_arm));
            if !satisfied {
                let note = if req_arm.is_failure_arrow {
                    "required partial failure arrow is not satisfied (junk totalization rejected)"
                } else {
                    "required operation arrow signature is not satisfied"
                };
                errs.push(TheoryError::MemberMismatch {
                    model: mname.to_owned(),
                    theory: tname.to_owned(),
                    member: oname.to_owned(),
                    detail: format!("arrow arm #{arm_idx}: {note}"),
                    span: got.span,
                });
            }
        }
    }
}

fn arrow_satisfies(arena: &TypeArena, got: &ArrowRequirement, req: &ArrowRequirement) -> bool {
    if got.param_types.len() != req.param_types.len()
        || got.is_failure_arrow != req.is_failure_arrow
        || got.guard != req.guard
    {
        return false;
    }
    for (&gp, &rp) in got.param_types.iter().zip(req.param_types.iter()) {
        if !matches!(is_subtype(arena, rp, gp), Ok(true)) {
            return false;
        }
    }
    matches!(is_subtype(arena, got.ret_type, req.ret_type), Ok(true))
}

fn check_model_erased_preds(
    theory: &ExpandedTheory,
    model: &ModelDecl,
    interner: &Interner,
    tname: &str,
    mname: &str,
    errs: &mut Vec<TheoryError>,
) {
    let mut pred_map: FastHashMap<SymId, (bool, zed_span::Span)> =
        FastHashMap::with_capacity_and_hasher(model.erased_preds.len(), Default::default());
    for &(n, pure, sp) in &model.erased_preds {
        if pred_map.insert(n, (pure, sp)).is_some() {
            errs.push(TheoryError::DuplicateMember {
                theory: tname.to_owned(),
                member: sym_str(interner, n).to_owned(),
                detail: format!(
                    "duplicate `@erased` predicate `{}` in model `{mname}`",
                    sym_str(interner, n)
                ),
                span: sp,
            });
        }
    }
    for req in &theory.erased_predicates {
        let pname = sym_str(interner, req.name);
        match pred_map.get(&req.name) {
            None => errs.push(TheoryError::MissingMember {
                model: mname.to_owned(),
                theory: tname.to_owned(),
                kind: "@erased predicate",
                member: pname.to_owned(),
                span: model.span,
            }),
            Some(&(false, sp)) => errs.push(TheoryError::MemberMismatch {
                model: mname.to_owned(),
                theory: tname.to_owned(),
                member: pname.to_owned(),
                detail: "`@erased` predicate implementation must be pure".to_owned(),
                span: sp,
            }),
            Some(&(true, _)) => {}
        }
    }
}

fn check_model_laws(
    theory: &ExpandedTheory,
    model: &ModelDecl,
    interner: &Interner,
    tname: &str,
    mname: &str,
    errs: &mut Vec<TheoryError>,
) -> TheoryEvidenceGrade {
    let mut proof_map: FastHashMap<SymId, &ModelLawProof> =
        FastHashMap::with_capacity_and_hasher(model.law_proofs.len(), Default::default());
    let mut failed_laws: FastHashSet<SymId> = FastHashSet::default();
    for proof in &model.law_proofs {
        let lname = sym_str(interner, proof.law_name);
        if proof.is_refuted {
            let wit = proof.counterexample.as_deref().unwrap_or("counterexample");
            errs.push(TheoryError::UnprovedLaw {
                model: mname.to_owned(),
                theory: tname.to_owned(),
                law: lname.to_owned(),
                detail: format!("law refuted on model ({wit}); waivers cannot override refutation"),
                span: proof.span,
            });
            failed_laws.insert(proof.law_name);
        }
        if proof_map.insert(proof.law_name, proof).is_some() {
            errs.push(TheoryError::DuplicateMember {
                theory: tname.to_owned(),
                member: lname.to_owned(),
                detail: format!("duplicate law proof `{lname}` in model `{mname}`"),
                span: proof.span,
            });
            failed_laws.insert(proof.law_name);
        }
    }
    let mut min_grade = TheoryEvidenceGrade::Proved;
    for law in &theory.laws {
        if failed_laws.contains(&law.name) {
            continue;
        }
        let lname = sym_str(interner, law.name);
        let Some(proof) = proof_map.get(&law.name) else {
            errs.push(TheoryError::UnprovedLaw {
                model: mname.to_owned(),
                theory: tname.to_owned(),
                law: lname.to_owned(),
                detail: "no proof-grade discharge supplied for theory law".to_owned(),
                span: model.span,
            });
            continue;
        };
        if !proof.grade.is_proof_grade() || proof.grade == TheoryEvidenceGrade::Axiom {
            errs.push(TheoryError::UnprovedLaw {
                model: mname.to_owned(),
                theory: tname.to_owned(),
                law: lname.to_owned(),
                detail: format!(
                    "achieved grade `{:?}` is rejected (requires CheckedExhaustive or Proved; models may not self-assert `Axiom` per 04-04:31)",
                    proof.grade
                ),
                span: proof.span,
            });
            continue;
        }
        min_grade = min_grade.meet(proof.grade);
    }
    min_grade
}

pub(super) fn topo_order_batch(
    decls: &[(TheoryDecl, Vec<SymId>)],
    existing: &FastHashMap<SymId, TheoryId>,
    interner: &Interner,
) -> Result<Vec<usize>, Vec<TheoryError>> {
    let n = decls.len();
    let mut batch_idx: FastHashMap<SymId, usize> =
        FastHashMap::with_capacity_and_hasher(n, Default::default());
    for (i, (d, _)) in decls.iter().enumerate() {
        batch_idx.insert(d.name, i);
    }
    let mut color = vec![0u8; n];
    let mut order = Vec::with_capacity(n);
    let mut stack: Vec<(usize, usize)> = Vec::new();
    let mut path: Vec<usize> = Vec::new();

    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        stack.push((start, 0));
        path.push(start);
        while let Some((u, edge_i)) = stack.last_mut() {
            let u_idx = *u;
            let bases = &decls[u_idx].1;
            if *edge_i < bases.len() {
                let base_sym = bases[*edge_i];
                *edge_i += 1;
                if existing.contains_key(&base_sym) {
                    continue;
                }
                let Some(&v_idx) = batch_idx.get(&base_sym) else {
                    return Err(vec![TheoryError::UnknownBaseTheory {
                        theory: sym_str(interner, decls[u_idx].0.name).to_owned(),
                        base: TheoryId(u32::MAX),
                        span: decls[u_idx].0.span,
                    }]);
                };
                if color[v_idx] == 1 {
                    let pos = path.iter().position(|&x| x == v_idx).unwrap_or(0);
                    let mut names: Vec<&str> = path[pos..]
                        .iter()
                        .map(|&k| sym_str(interner, decls[k].0.name))
                        .collect();
                    names.push(sym_str(interner, decls[v_idx].0.name));
                    return Err(vec![TheoryError::ImportCycle {
                        cycle: names.join(" -> "),
                        span: decls[u_idx].0.span,
                    }]);
                }
                if color[v_idx] == 0 {
                    color[v_idx] = 1;
                    stack.push((v_idx, 0));
                    path.push(v_idx);
                }
            } else {
                color[u_idx] = 2;
                order.push(u_idx);
                stack.pop();
                path.pop();
            }
        }
    }
    Ok(order)
}

fn carrier_args_digest(carrier_name: SymId, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str("zed.check.theories.carrier.v1");
    h.write_str(sym_str(interner, carrier_name));
    h.finish()
}

fn compute_law_proofs_digest(proofs: &[ModelLawProof], interner: &Interner) -> Digest {
    let mut sorted: Vec<(&str, &ModelLawProof)> = proofs
        .iter()
        .map(|p| (sym_str(interner, p.law_name), p))
        .collect();
    sorted.sort_unstable_by(|a, b| {
        a.0.cmp(b.0)
            .then_with(|| (a.1.grade as u8).cmp(&(b.1.grade as u8)))
            .then_with(|| a.1.is_refuted.cmp(&b.1.is_refuted))
            .then_with(|| a.1.witness_digest.cmp(&b.1.witness_digest))
    });
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.check.theories.law_proofs.v1");
    h.write_u64(sorted.len() as u64);
    for (name, p) in sorted {
        h.write_str(name);
        h.write_u8(p.grade as u8);
        h.write_u8(u8::from(p.is_refuted));
        h.write_digest(p.witness_digest);
    }
    h.finish()
}
