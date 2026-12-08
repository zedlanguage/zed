#![forbid(unsafe_code)]

//! Canonical deterministic binary encoder and framed BLAKE3 digests for
//! [`super::EGraphCert`] (`R7-02a/egraph-cert`).

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_zir::{AliasClass, CostHint, EdgeFact, ValueId, ZirModule};

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::codec::Writer;

use super::error::{EGraphVerifyError, EGraphVerifyReport};
use super::policy::{BoundSorts, VerifyPolicy};
use super::replay::verify_egraph_cert_bound;
use super::term::{CertNode, CertSort, CertTermId};
use super::types::{CertJustification, CertStep, EGraphCert, TraceOrderPreservationWitness};
use super::{EGRAPH_CERT_HASH_TAG, EGRAPH_TERM_HASH_TAG, KIND_EGRAPH_CERT};

/// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of `cert`
/// (excluding `cert.cert_digest` itself).
#[must_use]
pub fn compute_egraph_cert_digest(cert: &EGraphCert) -> Digest {
    let mut w = Writer::default();
    write_cert_body(&mut w, cert);
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(EGRAPH_CERT_HASH_TAG);
    h.write_bytes(&w.into_bytes());
    h.finish()
}

/// Computes α- and sharing-canonical framed BLAKE3-256 digests for every node
/// in `terms` in a single strictly iterative `O(|terms|)` bottom-up pass.
#[must_use]
pub(crate) fn compute_all_term_dag_digests(terms: &[CertNode]) -> Option<Vec<Digest>> {
    let mut digests: Vec<Digest> = Vec::with_capacity(terms.len());
    for (idx, node) in terms.iter().enumerate() {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str(EGRAPH_TERM_HASH_TAG);
        if !hash_term_node(&mut h, node, idx, &digests) {
            return None;
        }
        digests.push(h.finish());
    }
    Some(digests)
}

/// Returns `true` when `fact` carries any refinement beyond `(ty, purity)`.
#[must_use]
pub(crate) fn is_refined_edge_fact(fact: &EdgeFact) -> bool {
    fact.domain.is_some()
        || fact.alias != AliasClass::Unknown
        || fact.cost != CostHint::Unknown
        || fact.fact_addr.is_some()
}

/// Returns `true` iff `after` preserves exact `(ty, purity)` and introduces no
/// unverified refinement (`domain`/`alias`/`cost`/`fact_addr`) beyond `before`.
#[must_use]
pub(crate) fn edge_fact_sound_after(before: Option<&EdgeFact>, after: Option<&EdgeFact>) -> bool {
    match (before, after) {
        (Some(b), Some(a)) => {
            b.ty == a.ty
                && b.purity == a.purity
                && (a.domain.is_none() || a.domain == b.domain)
                && (a.alias == AliasClass::Unknown || a.alias == b.alias)
                && (a.cost == CostHint::Unknown || a.cost == b.cost)
                && (a.fact_addr.is_none() || a.fact_addr == b.fact_addr)
        }
        (None, None) => true,
        _ => false,
    }
}

/// Computes sort- and edge-fact-bound bottom-up BLAKE3-256 digests for every
/// node in `terms` in a single `O(|terms|)` pass.
#[must_use]
pub(crate) fn compute_typed_term_digests(
    terms: &[CertNode],
    raw_digests: &[Digest],
    sorts: &[CertSort],
    vids: &[ValueId],
    module: &ZirModule,
) -> (Vec<Digest>, Vec<u32>) {
    let mut typed = Vec::with_capacity(terms.len());
    let mut refined = Vec::new();
    for (idx, node) in terms.iter().enumerate() {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zed.egraph_typed_term.v1");
        h.write_digest(raw_digests[idx]);
        h.write_u8(sorts[idx] as u8);
        if let Some(fact) = module.edge_facts.get(vids[idx].0 as usize) {
            if is_refined_edge_fact(fact) {
                h.write_u8(1);
                h.write_str(&format!(
                    "{:?}|{:?}|{:?}|{:?}",
                    fact.domain, fact.alias, fact.cost, fact.fact_addr
                ));
                refined.push(idx as u32);
            } else {
                h.write_u8(0);
            }
        }
        node.for_each_child(|c| h.write_digest(typed[c.0 as usize]));
        typed.push(h.finish());
    }
    (typed, refined)
}

/// Validates every direct-call `CertNode::Op { tag >= tag_base }` against the
/// callee's declared `(param_sorts, result_sort)` signature.
pub(crate) fn validate_direct_apply_sorts(
    raw_terms: &[CertNode],
    raw_sorts: &[CertSort],
    tag_base: u32,
    op_sigs: &FastHashMap<u32, (Vec<CertSort>, CertSort)>,
) -> Result<(), EGraphVerifyError> {
    for (idx, node) in raw_terms.iter().enumerate() {
        if let CertNode::Op { tag, args } = node
            && *tag >= tag_base
        {
            let Some((psorts, rsort)) = op_sigs.get(tag) else {
                return Err(EGraphVerifyError::ModuleBindingMismatch {
                    reason: "direct Apply targets unknown function",
                });
            };
            if args.len() != psorts.len()
                || raw_sorts[idx] != *rsort
                || args
                    .iter()
                    .zip(psorts.iter())
                    .any(|(&a, &ps)| raw_sorts[a.0 as usize] != ps)
            {
                return Err(EGraphVerifyError::ModuleBindingMismatch {
                    reason: "direct Apply sort or arity mismatch",
                });
            }
        }
    }
    Ok(())
}

/// Fails closed if any after-module node carries a refined edge fact
/// (`domain`/`alias`/`cost`/`fact_addr`) not identically present in `before`.
pub(crate) fn check_after_refined_facts(
    b_typed: &[Digest],
    b_refined: &[u32],
    a_typed: &[Digest],
    a_refined: &[u32],
) -> Result<(), EGraphVerifyError> {
    if a_refined.is_empty() {
        return Ok(());
    }
    let before_set: FastHashSet<Digest> = b_refined.iter().map(|&i| b_typed[i as usize]).collect();
    if a_refined
        .iter()
        .all(|&i| before_set.contains(&a_typed[i as usize]))
    {
        Ok(())
    } else {
        Err(EGraphVerifyError::ModuleBindingMismatch {
            reason: "unverified after-module edge fact refinement",
        })
    }
}

pub(crate) fn check_var_sorts_against_params(cert: &EGraphCert, param_sorts: &[CertSort]) -> bool {
    for &(v, s) in &cert.var_sorts {
        if s == CertSort::Opaque {
            continue;
        }
        if let Some(&ps) = param_sorts.get(v as usize)
            && ps != s
        {
            return false;
        }
    }
    true
}

pub(crate) fn reverify_cert_bound(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
    param_sorts: &[CertSort],
    op_sigs: &FastHashMap<u32, (Vec<CertSort>, CertSort)>,
    root_sort: CertSort,
) -> Result<EGraphVerifyReport, EGraphVerifyError> {
    let mut bound_policy = policy.clone();
    for (idx, &ps) in param_sorts.iter().enumerate() {
        if let Ok(slot) = u32::try_from(idx) {
            bound_policy.required_var_sorts.push((slot, ps));
        }
    }
    let bound = BoundSorts {
        op_sigs: op_sigs.clone(),
        root_sort: Some(root_sort),
    };
    verify_egraph_cert_bound(cert, &bound_policy, &bound)
}

/// Computes an α- and sharing-canonical framed BLAKE3-256 digest of the term
/// DAG rooted at `root` inside `terms` in strictly iterative `O(|terms|)` time.
#[must_use]
pub fn compute_term_dag_digest(terms: &[CertNode], root: CertTermId) -> Option<Digest> {
    if (root.0 as usize) >= terms.len() {
        return None;
    }
    compute_all_term_dag_digests(terms).map(|d| d[root.0 as usize])
}

fn hash_term_node(h: &mut Hasher, node: &CertNode, idx: usize, digests: &[Digest]) -> bool {
    let mut valid = true;
    node.for_each_child(|c| {
        if (c.0 as usize) >= idx {
            valid = false;
        }
    });
    if !valid {
        return false;
    }
    if !hash_scalar_node(h, node) {
        hash_compound_node(h, node, digests);
    }
    true
}

fn hash_scalar_node(h: &mut Hasher, node: &CertNode) -> bool {
    match node {
        CertNode::ConstInt(v) => {
            h.write_u8(1);
            let mut w = Writer::default();
            w.int(v);
            h.write_bytes(&w.into_bytes());
            true
        }
        CertNode::ConstRat(r) => {
            h.write_u8(2);
            let mut w = Writer::default();
            w.int(r.num_ref());
            w.int(r.den_ref());
            h.write_bytes(&w.into_bytes());
            true
        }
        CertNode::ConstF64(f) => {
            h.write_u8(3);
            h.write_u64(f.to_bits());
            true
        }
        CertNode::ConstF32(f) => {
            h.write_u8(4);
            h.write_u32(f.to_bits());
            true
        }
        CertNode::ConstBool(b) => {
            h.write_u8(5);
            h.write_bool(*b);
            true
        }
        CertNode::Var(v) => {
            h.write_u8(6);
            h.write_u32(*v);
            true
        }
        _ => false,
    }
}

fn hash_compound_node(h: &mut Hasher, node: &CertNode, digests: &[Digest]) {
    match node {
        CertNode::Unary(op, a) => {
            h.write_u8(7);
            h.write_u8(*op as u8);
            h.write_digest(digests[a.0 as usize]);
        }
        CertNode::Binary(op, a, b) => {
            h.write_u8(8);
            h.write_u8(*op as u8);
            h.write_digest(digests[a.0 as usize]);
            h.write_digest(digests[b.0 as usize]);
        }
        CertNode::AcMulti(op, args) => {
            h.write_u8(9);
            h.write_u8(*op as u8);
            h.write_u64(args.len() as u64);
            let mut child_ds: Vec<Digest> = args.iter().map(|c| digests[c.0 as usize]).collect();
            child_ds.sort_unstable();
            for d in child_ds {
                h.write_digest(d);
            }
        }
        CertNode::CtSelect {
            cond,
            then_val,
            else_val,
        } => {
            h.write_u8(10);
            h.write_digest(digests[cond.0 as usize]);
            h.write_digest(digests[then_val.0 as usize]);
            h.write_digest(digests[else_val.0 as usize]);
        }
        CertNode::Op { tag, args } => {
            h.write_u8(11);
            h.write_u32(*tag);
            h.write_u64(args.len() as u64);
            for c in args {
                h.write_digest(digests[c.0 as usize]);
            }
        }
        CertNode::ConstInt(_)
        | CertNode::ConstRat(_)
        | CertNode::ConstF64(_)
        | CertNode::ConstF32(_)
        | CertNode::ConstBool(_)
        | CertNode::Var(_) => {}
    }
}

/// Encodes `cert` into its canonical deterministic binary representation.
#[must_use]
pub fn encode_egraph_cert(cert: &EGraphCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_EGRAPH_CERT);
    write_cert_body(&mut w, cert);
    w.digest(&cert.cert_digest);
    w.into_bytes()
}

fn write_cert_body(w: &mut Writer, cert: &EGraphCert) {
    w.count(cert.terms.len());
    for node in &cert.terms {
        write_node(w, node);
    }
    w.u32v(cert.initial_root.0);
    w.u32v(cert.final_root.0);
    w.count(cert.secret_vars.len());
    for &v in &cert.secret_vars {
        w.u32v(v);
    }
    w.count(cert.secret_roots.len());
    for &t in &cert.secret_roots {
        w.u32v(t.0);
    }
    w.tag(cert.active_flags.bits());
    w.count(cert.steps.len());
    for step in &cert.steps {
        write_step(w, step);
    }
    match &cert.trace_preservation {
        None => w.tag(0),
        Some(tw) => {
            w.tag(1);
            write_trace_witness(w, tw);
        }
    }
    w.count(cert.var_sorts.len());
    for &(v, sort) in &cert.var_sorts {
        w.u32v(v);
        w.tag(sort as u8);
    }
}

fn write_node(w: &mut Writer, node: &CertNode) {
    match node {
        CertNode::ConstInt(v) => {
            w.tag(1);
            w.int(v);
        }
        CertNode::ConstRat(r) => {
            w.tag(2);
            w.int(r.num_ref());
            w.int(r.den_ref());
        }
        CertNode::ConstF64(f) => {
            w.tag(3);
            w.raw(&f.to_bits().to_le_bytes());
        }
        CertNode::ConstF32(f) => {
            w.tag(4);
            w.raw(&f.to_bits().to_le_bytes());
        }
        CertNode::ConstBool(b) => {
            w.tag(5);
            w.tag(u8::from(*b));
        }
        CertNode::Var(v) => {
            w.tag(6);
            w.u32v(*v);
        }
        CertNode::Unary(op, a) => {
            w.tag(7);
            w.tag(*op as u8);
            w.u32v(a.0);
        }
        CertNode::Binary(op, a, b) => {
            w.tag(8);
            w.tag(*op as u8);
            w.u32v(a.0);
            w.u32v(b.0);
        }
        CertNode::AcMulti(op, args) => {
            w.tag(9);
            w.tag(*op as u8);
            w.count(args.len());
            for a in args {
                w.u32v(a.0);
            }
        }
        CertNode::CtSelect {
            cond,
            then_val,
            else_val,
        } => {
            w.tag(10);
            w.u32v(cond.0);
            w.u32v(then_val.0);
            w.u32v(else_val.0);
        }
        CertNode::Op { tag, args } => {
            w.tag(11);
            w.u32v(*tag);
            w.count(args.len());
            for a in args {
                w.u32v(a.0);
            }
        }
    }
}

fn write_step(w: &mut Writer, step: &CertStep) {
    w.u32v(step.lhs.0);
    w.u32v(step.rhs.0);
    match &step.justification {
        CertJustification::Reflexivity => w.tag(0),
        CertJustification::Rule {
            rule_id,
            forward,
            safety,
        } => {
            w.tag(1);
            w.u32v(*rule_id);
            w.tag(u8::from(*forward));
            w.tag(*safety as u8);
        }
        CertJustification::ConstantFold { forward, safety } => {
            w.tag(2);
            w.tag(u8::from(*forward));
            w.tag(*safety as u8);
        }
        CertJustification::AcCanonicalize { forward } => {
            w.tag(3);
            w.tag(u8::from(*forward));
        }
        CertJustification::Congruence { child_proofs } => {
            w.tag(4);
            w.count(child_proofs.len());
            for &p in child_proofs {
                w.u32v(p);
            }
        }
        CertJustification::Chain { step_ids } => {
            w.tag(5);
            w.count(step_ids.len());
            for &s in step_ids {
                w.u32v(s);
            }
        }
    }
}

fn write_trace_witness(w: &mut Writer, tw: &TraceOrderPreservationWitness) {
    w.digest(&tw.before_module_alpha_hash);
    w.digest(&tw.before_trace_cert_digest);
    w.digest(&tw.after_module_alpha_hash);
    w.digest(&tw.after_trace_cert_digest);
    w.count(tw.preserved_versions.len());
    for entry in &tw.preserved_versions {
        w.u32v(entry.after_value.0);
        w.u32v(entry.before_value.0);
        w.uvarint(entry.expected_rank.epoch);
        w.uvarint(entry.expected_rank.step);
    }
}
