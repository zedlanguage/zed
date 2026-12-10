//! Derive the expected witness kinds, subjects and budgets from the checked unit.
#![forbid(unsafe_code)]

use anyhow::{Context, Result, ensure};
use std::collections::BTreeMap;
use zed_driver::{CompiledUnit, verify_linear_certificate};
use zed_hash::Digest;
use zed_verify::{
    CostCert, ErrorBudget, FpTaylorDag, LawContext, LinearWitness, PROOF_KERNEL_VERSION,
    ProofCacheKey, ProofKernelReplayInput, ReplayContext, TraceOrderReplayInput, WitnessBlock,
    WitnessKind, ZedProofArtifact, certify_fptaylor, cost_cert_digest, dag_digest,
    decode_fptaylor_cert, decode_linear_witness, encode_cost_cert, encode_fptaylor_cert,
    encode_linear_witness, encode_trace_order_cert, verify_proof_artifact_replay_only,
};

use super::{cost::checked_fn_to_cert, goals, numeric};

enum Subject {
    Trace,
    Contract(goals::Goal),
    Linear(LinearWitness),
    Numeric(FpTaylorDag, ErrorBudget),
    Cost(CostCert),
}

pub(super) struct Subjects(BTreeMap<Digest, Subject>);

impl Subjects {
    pub fn collect(unit: &CompiledUnit) -> Result<Self> {
        let module = &unit
            .residual()
            .context("missing residual ZIR")?
            .residual_module;
        let mut subjects = BTreeMap::from([(
            zed_zir::alpha_hash_module(module, &unit.interner)?,
            Subject::Trace,
        )]);
        let (goals, linear) = goals::collect_with_linear(unit)?;
        for (digest, goal) in goals {
            subjects.insert(digest, Subject::Contract(goal));
        }
        for (digest, witness) in linear {
            subjects.insert(digest, Subject::Linear(witness));
        }
        let contracts = &unit.staged.typed.contracts;
        for cf in &contracts.costs {
            subjects.insert(
                cf.subject_digest,
                Subject::Cost(checked_fn_to_cert(cf, contracts.cost_required)),
            );
        }
        for site in &contracts.approximate {
            let dag = numeric::lowered_to_fptaylor(&site.dag);
            let budget = numeric::spec_to_budget(&site.spec)?;
            let digest = dag_digest(&dag);
            if let Some(Subject::Numeric(_, existing)) = subjects.get(&digest) {
                ensure!(budget == *existing, "multiple budgets for one numeric DAG");
            }
            subjects.insert(digest, Subject::Numeric(dag, budget));
        }
        Ok(Self(subjects))
    }

    pub fn issue(&self, unit: &CompiledUnit) -> Result<ZedProofArtifact> {
        let laws = LawContext::new();
        let mut entries = Vec::with_capacity(self.0.len());
        for (&id, subject) in &self.0 {
            let (kind, payload) = match subject {
                Subject::Trace => (
                    WitnessKind::TraceOrderCert,
                    encode_trace_order_cert(
                        unit.trace_order_cert
                            .as_ref()
                            .context("missing trace certificate")?,
                    ),
                ),
                Subject::Contract(g) => (WitnessKind::ProofKernel, g.witness(&laws)?),
                Subject::Linear(w) => (WitnessKind::LinearCert, encode_linear_witness(w)),
                Subject::Cost(c) => (WitnessKind::CostCert, encode_cost_cert(c)),
                Subject::Numeric(d, b) => (
                    WitnessKind::FpTaylorCert,
                    encode_fptaylor_cert(&certify_fptaylor(d, b.clone())?),
                ),
            };
            entries.push((id, key(id), WitnessBlock::new(kind, payload)));
        }
        Ok(ZedProofArtifact::build(PROOF_KERNEL_VERSION, entries)?)
    }

    pub fn replay(&self, unit: &CompiledUnit, bundle: &ZedProofArtifact) -> Result<()> {
        ensure!(
            bundle.subjects.len() == self.0.len(),
            "proof subject count mismatch"
        );
        let module = &unit
            .residual()
            .context("missing residual ZIR")?
            .residual_module;
        let laws = LawContext::new();
        let mut ctx = ReplayContext::new();
        for ((&id, subject), binding) in self.0.iter().zip(&bundle.subjects) {
            ensure!(
                binding.subject_digest == id && binding.cache_key == key(id),
                "wrong proof subject"
            );
            ctx.expected_subjects.push(id);
            let i = bundle
                .witnesses
                .binary_search_by_key(&binding.witness_digest, |w| w.witness_digest)
                .ok()
                .context("missing proof witness")?;
            let w = &bundle.witnesses[i];
            let kind = match subject {
                Subject::Trace => {
                    ctx.trace_order_inputs.insert(
                        id,
                        TraceOrderReplayInput {
                            module,
                            interner: &unit.interner,
                        },
                    );
                    WitnessKind::TraceOrderCert
                }
                Subject::Contract(g) => {
                    ctx.proof_kernel_inputs.insert(
                        id,
                        ProofKernelReplayInput {
                            ctx: &laws,
                            goal: &g.proposition,
                        },
                    );
                    WitnessKind::ProofKernel
                }
                Subject::Linear(expected) => {
                    let decoded = decode_linear_witness(&w.payload)?;
                    ensure!(
                        decoded.problem == expected.problem,
                        "linear problem mismatch"
                    );
                    verify_linear_certificate(&decoded, expected.problem.goal.is_none())?;
                    WitnessKind::LinearCert
                }
                Subject::Cost(c) => {
                    ctx.cost_cert_inputs.insert(id, cost_cert_digest(c));
                    WitnessKind::CostCert
                }
                Subject::Numeric(d, budget) => {
                    ensure!(
                        decode_fptaylor_cert(&w.payload)?.budget == *budget,
                        "numeric budget mismatch"
                    );
                    ctx.fptaylor_dags.insert(id, d);
                    WitnessKind::FpTaylorCert
                }
            };
            ensure!(w.kind == kind, "wrong certificate kind");
        }
        verify_proof_artifact_replay_only(bundle, &ctx)?;
        Ok(())
    }
}

fn key(id: Digest) -> ProofCacheKey {
    ProofCacheKey::new(id, PROOF_KERNEL_VERSION, vec![], vec![])
}

#[cfg(test)]
#[path = "../../tests/support/contracts_scaling.rs"]
mod scaling;
