//! Bounds-checked canonical binary decoder for [`TerminationCert`]
//! (`R4-02a/term-verify`).

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::Reader;
use crate::linear::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, VarDomain,
};
use crate::termination::{
    AffineMeasure, CombinatorSiteWitness, ExternalCalleeObligation, FixHeightWitness, LexLevelSpec,
    LinearObligationWitness, LoopWitnessKind, MeasureCallWitness, NumericEdgeWitness,
    SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert,
};
use crate::termination_codec::KIND_TERMINATION_CERT;

/// Decodes a canonical [`TerminationCert`] binary payload with full bounds &
/// anti-OOM checks.
///
/// # Errors
/// Returns [`CertError`] on bad magic, version, kind, truncation, overflow,
/// invalid UTF-8, unknown tags, or trailing bytes.
pub fn decode_termination_cert(bytes: &[u8]) -> Result<TerminationCert, CertError> {
    let mut r = Reader::new(bytes);
    if r.take(CERT_MAGIC.len())? != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver = r.take(2)?;
    let found = u16::from_le_bytes([ver[0], ver[1]]);
    if found != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found });
    }
    let kind = r.byte()?;
    if kind != KIND_TERMINATION_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_TERMINATION_CERT,
            found: kind,
        });
    }
    let cert = read_termination_cert_body(&mut r)?;
    r.finish()?;
    Ok(cert)
}

pub(crate) fn read_termination_cert_body(r: &mut Reader<'_>) -> Result<TerminationCert, CertError> {
    let scc = read_scc(r)?;
    let digest = r.digest()?;
    Ok(TerminationCert { scc, digest })
}

const fn bad_tag(offset: usize, tag: u8) -> CertError {
    CertError::InvalidTag { offset, tag }
}

fn read_vec<'a, T>(
    r: &mut Reader<'a>,
    min_bytes: usize,
    mut f: impl FnMut(&mut Reader<'a>) -> Result<T, CertError>,
) -> Result<Vec<T>, CertError> {
    let count = r.count_min(min_bytes)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(f(r)?);
    }
    Ok(out)
}

fn read_opt<'a, T>(
    r: &mut Reader<'a>,
    f: impl FnOnce(&mut Reader<'a>) -> Result<T, CertError>,
) -> Result<Option<T>, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(None),
        1 => Ok(Some(f(r)?)),
        tag => Err(bad_tag(offset, tag)),
    }
}

fn read_bool(r: &mut Reader<'_>) -> Result<bool, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(false),
        1 => Ok(true),
        tag => Err(bad_tag(offset, tag)),
    }
}

fn read_str(r: &mut Reader<'_>) -> Result<String, CertError> {
    let offset = r.offset();
    let len = r.count_min(1)?;
    let bytes = r.take(len)?;
    std::str::from_utf8(bytes)
        .map(str::to_owned)
        .map_err(|_| bad_tag(offset, 0xff))
}

fn read_i64_int(r: &mut Reader<'_>, offset: usize) -> Result<i64, CertError> {
    r.int()?
        .as_small()
        .ok_or(CertError::VarintOutOfRange { offset })
}

fn read_scc(r: &mut Reader<'_>) -> Result<TerminationSccCert, CertError> {
    let scc_id = r.u32v()?;
    let members = read_vec(r, 7, read_member)?;
    let call_edges = read_vec(r, 4, read_call_edge)?;
    let proof = read_proof(r, true)?;
    let claim_preallocated = read_bool(r)?;
    let claimed_static_bytes = read_opt(r, Reader::uvarint)?;
    Ok(TerminationSccCert {
        scc_id,
        members,
        call_edges,
        proof,
        claim_preallocated,
        claimed_static_bytes,
    })
}

fn read_member(r: &mut Reader<'_>) -> Result<TerminationMemberSpec, CertError> {
    let name = read_str(r)?;
    let param_count = r.u32v()?;
    let own_frame_bytes = r.uvarint()?;
    let has_heap_alloc = read_bool(r)?;
    let has_combinator_alloc = read_bool(r)?;
    let has_negative_mu_call = read_bool(r)?;
    let has_indirect_call = read_bool(r)?;
    let external_callees = read_vec(r, 3, |r| {
        Ok(ExternalCalleeObligation {
            name: read_str(r)?,
            is_proved_total: read_bool(r)?,
            static_bytes: read_opt(r, Reader::uvarint)?,
        })
    })?;
    Ok(TerminationMemberSpec {
        name,
        param_count,
        own_frame_bytes,
        has_heap_alloc,
        has_combinator_alloc,
        has_negative_mu_call,
        has_indirect_call,
        external_callees,
    })
}

fn read_call_edge(r: &mut Reader<'_>) -> Result<TermCallEdge, CertError> {
    let caller = r.u32v()?;
    let callee = r.u32v()?;
    let edges = read_vec(r, 4, read_size_edge)?;
    let is_tail_call = read_bool(r)?;
    let numeric_witnesses = read_vec(r, 4, |r| {
        Ok(SlotNumericWitness {
            src_param: r.u32v()?,
            dst_param: r.u32v()?,
            witness: read_numeric_witness(r)?,
        })
    })?;
    Ok(TermCallEdge {
        caller,
        callee,
        edges,
        is_tail_call,
        numeric_witnesses,
    })
}

fn read_size_edge(r: &mut Reader<'_>) -> Result<TermSizeEdge, CertError> {
    let src_param = r.u32v()?;
    let dst_param = r.u32v()?;
    let ro = r.offset();
    let rel = match r.byte()? {
        0 => TermSizeRel::Strict,
        1 => TermSizeRel::Weak,
        tag => return Err(bad_tag(ro, tag)),
    };
    let oo = r.offset();
    let origin = match r.byte()? {
        0 => TermEdgeOrigin::StructuralSubterm,
        1 => TermEdgeOrigin::NumericDiff,
        2 => TermEdgeOrigin::NumericDiv(read_i64_int(r, oo)?),
        tag => return Err(bad_tag(oo, tag)),
    };
    Ok(TermSizeEdge {
        src_param,
        dst_param,
        rel,
        origin,
    })
}

fn read_proof(
    r: &mut Reader<'_>,
    allow_wrapper: bool,
) -> Result<TerminationProofWitness, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 if allow_wrapper => Ok(TerminationProofWitness::Acyclic),
        1 => Ok(TerminationProofWitness::StructuralDescent {
            member_param: r.u32v()?,
        }),
        2 => Ok(TerminationProofWitness::NumericDescent {
            member_param: r.u32v()?,
            lower_bound: r.int()?,
        }),
        3 if allow_wrapper => Ok(TerminationProofWitness::FiniteCombinator {
            sites: read_vec(r, 2, |r| {
                Ok(CombinatorSiteWitness {
                    is_finite_receiver: read_bool(r)?,
                    body_is_total: read_bool(r)?,
                })
            })?,
        }),
        4 if allow_wrapper => Ok(TerminationProofWitness::BoundedLoop {
            loops: read_vec(r, 2, read_loop_witness)?,
        }),
        5 => Ok(TerminationProofWitness::LexicographicRank {
            levels: read_vec(r, 2, read_lex_level)?,
        }),
        6 => Ok(TerminationProofWitness::ExplicitMeasure {
            member_measures: read_vec(r, 2, read_affine_measure)?,
            call_witnesses: read_vec(r, 4, |r| {
                Ok(MeasureCallWitness {
                    call_edge_idx: r.u32v()?,
                    floor: read_linear_obligation(r)?,
                    decrease: read_linear_obligation(r)?,
                })
            })?,
        }),
        7 if allow_wrapper => Ok(TerminationProofWitness::FuelBounded {
            fuel: r.uvarint()?,
            exhaust_atom: read_str(r)?,
        }),
        8 if allow_wrapper => {
            let recursion = Box::new(read_proof(r, false)?);
            let embedded_loops = read_vec(r, 2, read_loop_witness)?;
            Ok(TerminationProofWitness::RecursiveWithLoops {
                recursion,
                embedded_loops,
            })
        }
        tag => Err(bad_tag(offset, tag)),
    }
}

fn read_lex_level(r: &mut Reader<'_>) -> Result<LexLevelSpec, CertError> {
    let lo = r.offset();
    match r.byte()? {
        0 => Ok(LexLevelSpec::ParamTuple {
            slots: read_vec(r, 1, |r| read_opt(r, Reader::u32v))?,
        }),
        1 => Ok(LexLevelSpec::SwapSum {
            member_idx: r.u32v()?,
            param_a: r.u32v()?,
            param_b: r.u32v()?,
        }),
        tag => Err(bad_tag(lo, tag)),
    }
}

fn read_loop_witness(r: &mut Reader<'_>) -> Result<LoopWitnessKind, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(LoopWitnessKind::FiniteFor {
            domain_is_finite: read_bool(r)?,
        }),
        1 => Ok(LoopWitnessKind::NumericVariant {
            initialized: read_bool(r)?,
            not_shadowed: read_bool(r)?,
            floor_bound: r.int()?,
            witness: Box::new(read_numeric_witness(r)?),
        }),
        2 => {
            let ho = r.offset();
            let height = match r.byte()? {
                0 => FixHeightWitness::FiniteDomain {
                    max_height: r.uvarint()?,
                },
                1 => FixHeightWitness::InvariantJoin {
                    invariant_operands: r.u32v()?,
                },
                tag => return Err(bad_tag(ho, tag)),
            };
            Ok(LoopWitnessKind::FiniteFix { height })
        }
        tag => Err(bad_tag(offset, tag)),
    }
}

fn read_numeric_witness(r: &mut Reader<'_>) -> Result<NumericEdgeWitness, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(NumericEdgeWitness::LinearDecrease {
            lower_bound: r.int()?,
            floor: read_linear_obligation(r)?,
            decrease: read_linear_obligation(r)?,
        }),
        1 => Ok(NumericEdgeWitness::ConstantHalving {
            divisor: read_i64_int(r, offset)?,
            lower_bound: r.int()?,
            floor: read_linear_obligation(r)?,
            decrease: read_linear_obligation(r)?,
        }),
        2 => Ok(NumericEdgeWitness::WeakNonIncrease {
            lower_bound: r.int()?,
            floor: read_linear_obligation(r)?,
            non_increase: read_linear_obligation(r)?,
        }),
        tag => Err(bad_tag(offset, tag)),
    }
}

fn read_affine_measure(r: &mut Reader<'_>) -> Result<AffineMeasure, CertError> {
    let terms = read_vec(r, 2, |r| Ok((r.u32v()?, r.int()?)))?;
    Ok(AffineMeasure {
        terms,
        constant: r.int()?,
    })
}

fn read_linear_obligation(r: &mut Reader<'_>) -> Result<LinearObligationWitness, CertError> {
    let domains = read_vec(r, 1, |r| {
        let off = r.offset();
        match r.byte()? {
            0 => Ok(VarDomain::Int),
            1 => Ok(VarDomain::Rat),
            tag => Err(bad_tag(off, tag)),
        }
    })?;
    let premises = read_vec(r, 2, read_ineq)?;
    let goal = read_opt(r, read_ineq)?;
    let steps = read_vec(r, 1, read_farkas_step)?;
    Ok(LinearObligationWitness {
        problem: LinearProblem {
            domains,
            premises,
            goal,
        },
        cert: FarkasCert { steps },
    })
}

fn read_farkas_step(r: &mut Reader<'_>) -> Result<FarkasStep, CertError> {
    let so = r.offset();
    match r.byte()? {
        0 => Ok(FarkasStep::Premise(r.u32v()?)),
        1 => Ok(FarkasStep::NegatedGoal),
        2 => {
            let w1 = r.int()?;
            let r1 = r.u32v()?;
            let w2 = r.int()?;
            let r2 = r.u32v()?;
            let divisor = read_opt(r, Reader::int)?;
            Ok(FarkasStep::Combine(Combine {
                w1,
                r1,
                w2,
                r2,
                divisor,
            }))
        }
        tag => Err(bad_tag(so, tag)),
    }
}

fn read_ineq(r: &mut Reader<'_>) -> Result<LinearIneq, CertError> {
    let terms = read_vec(r, 2, |r| {
        Ok(LinearTerm {
            var: r.u32v()?,
            coeff: r.int()?,
        })
    })?;
    Ok(LinearIneq {
        terms,
        bound: r.int()?,
    })
}
