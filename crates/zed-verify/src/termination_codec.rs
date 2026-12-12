//! Canonical binary encoder and framed `Domain::Zir` BLAKE3 digest for
//! [`TerminationCert`] (`R4-02a/term-verify`).

use zed_hash::{Digest, Domain, Hasher};
use zed_num::Int;

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::{CERT_MAGIC, domain_tag};
use crate::codec::Writer;
use crate::linear::{FarkasStep, LinearIneq};
use crate::termination::{
    AffineMeasure, FixHeightWitness, LexLevelSpec, LinearObligationWitness, LoopWitnessKind,
    NumericEdgeWitness, TermCallEdge, TermEdgeOrigin, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert,
};

/// Kind tag of an encoded [`TerminationCert`] inside `b"ZEDVCERT"`.
pub const KIND_TERMINATION_CERT: u8 = 3;
/// Framed `Domain::Zir` BLAKE3 domain-separation tag for [`TerminationCert`].
pub const TERM_CERT_HASH_TAG: &str = "zed.verify.termination.cert.v1";

/// Computes the canonical framed `Domain::Zir` BLAKE3-256 digest of `cert.scc`.
#[must_use]
pub fn compute_termination_cert_digest(cert: &TerminationCert) -> Digest {
    let mut w = Writer::default();
    write_scc(&mut w, &cert.scc);
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(TERM_CERT_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Encodes `cert` into its unique canonical binary representation.
#[must_use]
pub fn encode_termination_cert(cert: &TerminationCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_TERMINATION_CERT);
    write_termination_cert_body(&mut w, cert);
    w.into_bytes()
}

pub(crate) fn write_termination_cert_body(w: &mut Writer, cert: &TerminationCert) {
    write_scc(w, &cert.scc);
    w.digest(&cert.digest);
}

fn write_bool(w: &mut Writer, v: bool) {
    w.tag(u8::from(v));
}

fn write_str(w: &mut Writer, s: &str) {
    w.count(s.len());
    w.raw(s.as_bytes());
}

fn write_scc(w: &mut Writer, scc: &TerminationSccCert) {
    w.u32v(scc.scc_id);
    w.count(scc.members.len());
    for m in &scc.members {
        write_member(w, m);
    }
    w.count(scc.call_edges.len());
    for e in &scc.call_edges {
        write_call_edge(w, e);
    }
    write_proof(w, &scc.proof);
    write_bool(w, scc.claim_preallocated);
    match scc.claimed_static_bytes {
        None => w.tag(0),
        Some(b) => {
            w.tag(1);
            w.uvarint(b);
        }
    }
}

fn write_member(w: &mut Writer, m: &TerminationMemberSpec) {
    write_str(w, &m.name);
    w.u32v(m.param_count);
    w.uvarint(m.own_frame_bytes);
    write_bool(w, m.has_heap_alloc);
    write_bool(w, m.has_combinator_alloc);
    write_bool(w, m.has_negative_mu_call);
    write_bool(w, m.has_indirect_call);
    w.count(m.external_callees.len());
    for ext in &m.external_callees {
        write_str(w, &ext.name);
        write_bool(w, ext.is_proved_total);
        match ext.static_bytes {
            None => w.tag(0),
            Some(b) => {
                w.tag(1);
                w.uvarint(b);
            }
        }
    }
}

fn write_call_edge(w: &mut Writer, e: &TermCallEdge) {
    w.u32v(e.caller);
    w.u32v(e.callee);
    w.count(e.edges.len());
    for se in &e.edges {
        w.u32v(se.src_param);
        w.u32v(se.dst_param);
        w.tag(match se.rel {
            TermSizeRel::Strict => 0,
            TermSizeRel::Weak => 1,
        });
        match se.origin {
            TermEdgeOrigin::StructuralSubterm => w.tag(0),
            TermEdgeOrigin::NumericDiff => w.tag(1),
            TermEdgeOrigin::NumericDiv(d) => {
                w.tag(2);
                w.int(&Int::from(d));
            }
        }
    }
    write_bool(w, e.is_tail_call);
    w.count(e.numeric_witnesses.len());
    for sw in &e.numeric_witnesses {
        w.u32v(sw.src_param);
        w.u32v(sw.dst_param);
        write_numeric_witness(w, &sw.witness);
    }
}

fn write_proof(w: &mut Writer, root: &TerminationProofWitness) {
    let mut pending_loops: Vec<&[LoopWitnessKind]> = Vec::new();
    let mut cur = root;
    loop {
        match cur {
            TerminationProofWitness::Acyclic => w.tag(0),
            TerminationProofWitness::StructuralDescent { member_param } => {
                w.tag(1);
                w.u32v(*member_param);
            }
            TerminationProofWitness::NumericDescent {
                member_param,
                lower_bound,
            } => {
                w.tag(2);
                w.u32v(*member_param);
                w.int(lower_bound);
            }
            TerminationProofWitness::FiniteCombinator { sites } => {
                w.tag(3);
                w.count(sites.len());
                for s in sites {
                    write_bool(w, s.is_finite_receiver);
                    write_bool(w, s.body_is_total);
                }
            }
            TerminationProofWitness::BoundedLoop { loops } => {
                w.tag(4);
                w.count(loops.len());
                for lp in loops {
                    write_loop_witness(w, lp);
                }
            }
            TerminationProofWitness::LexicographicRank { levels } => {
                w.tag(5);
                w.count(levels.len());
                for lvl in levels {
                    write_lex_level(w, lvl);
                }
            }
            TerminationProofWitness::ExplicitMeasure {
                member_measures,
                call_witnesses,
            } => {
                w.tag(6);
                w.count(member_measures.len());
                for m in member_measures {
                    write_affine_measure(w, m);
                }
                w.count(call_witnesses.len());
                for cw in call_witnesses {
                    w.u32v(cw.call_edge_idx);
                    write_linear_obligation(w, &cw.floor);
                    write_linear_obligation(w, &cw.decrease);
                }
            }
            TerminationProofWitness::FuelBounded { fuel, exhaust_atom } => {
                w.tag(7);
                w.uvarint(*fuel);
                write_str(w, exhaust_atom);
            }
            TerminationProofWitness::RecursiveWithLoops {
                recursion,
                embedded_loops,
            } => {
                w.tag(8);
                pending_loops.push(embedded_loops.as_slice());
                cur = recursion;
                continue;
            }
        }
        break;
    }
    while let Some(embedded_loops) = pending_loops.pop() {
        w.count(embedded_loops.len());
        for lp in embedded_loops {
            write_loop_witness(w, lp);
        }
    }
}

fn write_lex_level(w: &mut Writer, lvl: &LexLevelSpec) {
    match lvl {
        LexLevelSpec::ParamTuple { slots } => {
            w.tag(0);
            w.count(slots.len());
            for opt_s in slots {
                match opt_s {
                    None => w.tag(0),
                    Some(s) => {
                        w.tag(1);
                        w.u32v(*s);
                    }
                }
            }
        }
        LexLevelSpec::SwapSum {
            member_idx,
            param_a,
            param_b,
        } => {
            w.tag(1);
            w.u32v(*member_idx);
            w.u32v(*param_a);
            w.u32v(*param_b);
        }
    }
}

fn write_loop_witness(w: &mut Writer, lp: &LoopWitnessKind) {
    match lp {
        LoopWitnessKind::FiniteFor { domain_is_finite } => {
            w.tag(0);
            write_bool(w, *domain_is_finite);
        }
        LoopWitnessKind::NumericVariant {
            initialized,
            not_shadowed,
            floor_bound,
            witness,
        } => {
            w.tag(1);
            write_bool(w, *initialized);
            write_bool(w, *not_shadowed);
            w.int(floor_bound);
            write_numeric_witness(w, witness);
        }
        LoopWitnessKind::FiniteFix { height } => {
            w.tag(2);
            match height {
                FixHeightWitness::FiniteDomain { max_height } => {
                    w.tag(0);
                    w.uvarint(*max_height);
                }
                FixHeightWitness::InvariantJoin { invariant_operands } => {
                    w.tag(1);
                    w.u32v(*invariant_operands);
                }
            }
        }
    }
}

fn write_numeric_witness(w: &mut Writer, nw: &NumericEdgeWitness) {
    match nw {
        NumericEdgeWitness::LinearDecrease {
            lower_bound,
            floor,
            decrease,
        } => {
            w.tag(0);
            w.int(lower_bound);
            write_linear_obligation(w, floor);
            write_linear_obligation(w, decrease);
        }
        NumericEdgeWitness::ConstantHalving {
            divisor,
            lower_bound,
            floor,
            decrease,
        } => {
            w.tag(1);
            w.int(&Int::from(*divisor));
            w.int(lower_bound);
            write_linear_obligation(w, floor);
            write_linear_obligation(w, decrease);
        }
        NumericEdgeWitness::WeakNonIncrease {
            lower_bound,
            floor,
            non_increase,
        } => {
            w.tag(2);
            w.int(lower_bound);
            write_linear_obligation(w, floor);
            write_linear_obligation(w, non_increase);
        }
    }
}

fn write_affine_measure(w: &mut Writer, m: &AffineMeasure) {
    w.count(m.terms.len());
    for (v, c) in &m.terms {
        w.u32v(*v);
        w.int(c);
    }
    w.int(&m.constant);
}

fn write_linear_obligation(w: &mut Writer, ob: &LinearObligationWitness) {
    w.count(ob.problem.domains.len());
    for &d in &ob.problem.domains {
        w.tag(domain_tag(d));
    }
    w.count(ob.problem.premises.len());
    for p in &ob.problem.premises {
        write_ineq(w, p);
    }
    match &ob.problem.goal {
        None => w.tag(0),
        Some(g) => {
            w.tag(1);
            write_ineq(w, g);
        }
    }
    w.count(ob.cert.steps.len());
    for step in &ob.cert.steps {
        write_farkas_step(w, step);
    }
}

fn write_farkas_step(w: &mut Writer, step: &FarkasStep) {
    match step {
        FarkasStep::Premise(id) => {
            w.tag(0);
            w.u32v(*id);
        }
        FarkasStep::NegatedGoal => w.tag(1),
        FarkasStep::Combine(c) => {
            w.tag(2);
            w.int(&c.w1);
            w.u32v(c.r1);
            w.int(&c.w2);
            w.u32v(c.r2);
            match &c.divisor {
                None => w.tag(0),
                Some(d) => {
                    w.tag(1);
                    w.int(d);
                }
            }
        }
    }
}

fn write_ineq(w: &mut Writer, ineq: &LinearIneq) {
    w.count(ineq.terms.len());
    for t in &ineq.terms {
        w.u32v(t.var);
        w.int(&t.coeff);
    }
    w.int(&ineq.bound);
}
