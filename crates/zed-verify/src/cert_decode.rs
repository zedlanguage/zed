//! Bounded canonical decoders mirroring the writers in [`crate::cert_codec`].

use crate::cert::{
    AlgebraLawId, BuilderKind, DomainFactKind, FusionCert, LinearWitness, RewriteStep,
    StepJustification, VerifyCert,
};
use crate::cert_error::CertError;
use crate::codec::Reader;
use crate::linear::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, VarDomain,
};

fn read_tag<T>(r: &mut Reader<'_>, decode: impl FnOnce(u8) -> Option<T>) -> Result<T, CertError> {
    let offset = r.offset();
    let tag = r.byte()?;
    decode(tag).ok_or(CertError::InvalidTag { offset, tag })
}

fn read_flag(r: &mut Reader<'_>) -> Result<bool, CertError> {
    read_tag(r, |t| match t {
        0 => Some(false),
        1 => Some(true),
        _ => None,
    })
}

fn read_ids(r: &mut Reader<'_>) -> Result<Vec<u32>, CertError> {
    let n = r.count()?;
    let mut ids = Vec::with_capacity(n);
    for _ in 0..n {
        ids.push(r.u32v()?);
    }
    Ok(ids)
}

fn read_ineq(r: &mut Reader<'_>) -> Result<LinearIneq, CertError> {
    let n = r.count_min(2)?;
    let mut terms = Vec::with_capacity(n);
    for _ in 0..n {
        let var = r.u32v()?;
        let coeff = r.int()?;
        terms.push(LinearTerm { var, coeff });
    }
    let bound = r.int()?;
    Ok(LinearIneq { terms, bound })
}

fn read_problem(r: &mut Reader<'_>) -> Result<LinearProblem, CertError> {
    let n = r.count()?;
    let mut domains = Vec::with_capacity(n);
    for _ in 0..n {
        domains.push(read_tag(r, |t| match t {
            0 => Some(VarDomain::Int),
            1 => Some(VarDomain::Rat),
            _ => None,
        })?);
    }
    let m = r.count_min(2)?;
    let mut premises = Vec::with_capacity(m);
    for _ in 0..m {
        premises.push(read_ineq(r)?);
    }
    let goal = if read_flag(r)? {
        Some(read_ineq(r)?)
    } else {
        None
    };
    Ok(LinearProblem {
        domains,
        premises,
        goal,
    })
}

fn read_step_op(r: &mut Reader<'_>) -> Result<FarkasStep, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(FarkasStep::Premise(r.u32v()?)),
        1 => Ok(FarkasStep::NegatedGoal),
        2 => {
            let w1 = r.int()?;
            let r1 = r.u32v()?;
            let w2 = r.int()?;
            let r2 = r.u32v()?;
            let divisor = if read_flag(r)? { Some(r.int()?) } else { None };
            Ok(FarkasStep::Combine(Combine {
                w1,
                r1,
                w2,
                r2,
                divisor,
            }))
        }
        tag => Err(CertError::InvalidTag { offset, tag }),
    }
}

fn read_farkas(r: &mut Reader<'_>) -> Result<FarkasCert, CertError> {
    let n = r.count()?;
    let mut steps = Vec::with_capacity(n);
    for _ in 0..n {
        steps.push(read_step_op(r)?);
    }
    Ok(FarkasCert { steps })
}

pub(crate) fn read_linear_witness(r: &mut Reader<'_>) -> Result<LinearWitness, CertError> {
    let problem = read_problem(r)?;
    let cert = read_farkas(r)?;
    Ok(LinearWitness { problem, cert })
}

fn read_fusion(r: &mut Reader<'_>) -> Result<FusionCert, CertError> {
    let builder = read_tag(r, |t| match t {
        0 => Some(BuilderKind::Appender),
        1 => Some(BuilderKind::Merger),
        2 => Some(BuilderKind::DictMerger),
        3 => Some(BuilderKind::GroupMerger),
        4 => Some(BuilderKind::VecMerger),
        _ => None,
    })?;
    let producers = read_ids(r)?;
    let consumers = read_ids(r)?;
    let fused = r.u32v()?;
    Ok(FusionCert {
        builder,
        producers,
        consumers,
        fused,
    })
}

fn read_justification(r: &mut Reader<'_>, step_idx: usize) -> Result<StepJustification, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => {
            let law = read_tag(r, AlgebraLawId::from_number)?;
            let side = if read_flag(r)? {
                Some(read_linear_witness(r)?)
            } else {
                None
            };
            Ok(StepJustification::Law { law, side })
        }
        1 => {
            let kind = read_tag(r, |t| match t {
                0 => Some(DomainFactKind::BoundsCheck),
                1 => Some(DomainFactKind::OverflowCheck),
                2 => Some(DomainFactKind::DivByZeroCheck),
                3 => Some(DomainFactKind::CongruenceElision),
                _ => None,
            })?;
            let witness = read_linear_witness(r)?;
            Ok(StepJustification::DomainFact { kind, witness })
        }
        2 => Ok(StepJustification::Fusion(read_fusion(r)?)),
        3 => {
            let law = read_tag(r, AlgebraLawId::from_number)?;
            let count = r.count_min(4)?;
            if count < 2 {
                return Err(CertError::NonCanonicalLawSides { step: step_idx });
            }
            let mut sides = Vec::with_capacity(count);
            let mut prev_digest: Option<zed_hash::Digest> = None;
            for _ in 0..count {
                let lw = read_linear_witness(r)?;
                let digest = crate::cert_codec::linear_witness_digest(&lw);
                if prev_digest.is_some_and(|p| p >= digest) {
                    return Err(CertError::NonCanonicalLawSides { step: step_idx });
                }
                prev_digest = Some(digest);
                sides.push(lw);
            }
            Ok(StepJustification::LawMulti { law, sides })
        }
        tag => Err(CertError::InvalidTag { offset, tag }),
    }
}

fn read_step(r: &mut Reader<'_>, step_idx: usize) -> Result<RewriteStep, CertError> {
    let before = r.digest()?;
    let after = r.digest()?;
    let matched = read_ids(r)?;
    let justification = read_justification(r, step_idx)?;
    Ok(RewriteStep {
        before,
        after,
        matched,
        justification,
    })
}

pub(crate) fn read_verify_cert(r: &mut Reader<'_>) -> Result<VerifyCert, CertError> {
    let initial = r.digest()?;
    let final_addr = r.digest()?;
    let n = r.count_min(66)?;
    let mut steps = Vec::with_capacity(n);
    for idx in 0..n {
        steps.push(read_step(r, idx)?);
    }
    Ok(VerifyCert {
        initial,
        final_addr,
        steps,
    })
}
