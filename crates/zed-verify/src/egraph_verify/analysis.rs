#![forbid(unsafe_code)]

//! Iterative carrier-sort, totality, IEEE float-taint, finite-float, and
//! monotone e-class union-find analysis for [`super::EGraphCert`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;

use super::MAX_CERT_ARITY;
use super::error::EGraphVerifyError;
use super::policy::VerifyPolicy;
use super::term::{
    CertAcOp, CertBinOp, CertNode, CertSort, CertTermId, CertUnaryOp, SecretTaint, TotalityFact,
};
use super::types::EGraphCert;
pub(crate) use super::uf::{EClassUnionFind, unify_sorts};

const TAG_IEEE_FADD: u32 = 0x1001;
const TAG_IEEE_FDIV: u32 = 0x1004;
const TAG_IEEE_FABS: u32 = 0x1006;

/// Monotone bottom-up derived per-term carrier, totality, taint & structural metadata.
pub(crate) struct TermAnalysis {
    pub(crate) sort: Vec<CertSort>,
    pub(crate) totality: Vec<TotalityFact>,
    pub(crate) secret: Vec<SecretTaint>,
    pub(crate) float_tainted: Vec<bool>,
    pub(crate) may_be_nan_or_inf: Vec<bool>,
    pub(crate) has_wipe: Vec<bool>,
}

pub(crate) fn is_ieee_op_tag(tag: u32) -> bool {
    (TAG_IEEE_FADD..=TAG_IEEE_FABS).contains(&tag)
}

fn validate_tables(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
) -> Result<(FastHashSet<u32>, FastHashMap<u32, CertSort>), EGraphVerifyError> {
    if cert.terms.is_empty() {
        return Err(EGraphVerifyError::InvalidTermId {
            term: cert.initial_root,
            term_count: 0,
        });
    }
    if !cert.secret_vars.windows(2).all(|w| w[0] < w[1]) {
        return Err(EGraphVerifyError::NonCanonicalSecretTable {
            table: "secret_vars",
        });
    }
    if !cert.secret_roots.windows(2).all(|w| w[0] < w[1]) {
        return Err(EGraphVerifyError::NonCanonicalSecretTable {
            table: "secret_roots",
        });
    }
    for &sr in &cert.secret_roots {
        if (sr.0 as usize) >= cert.terms.len() {
            return Err(EGraphVerifyError::InvalidTermId {
                term: sr,
                term_count: cert.terms.len(),
            });
        }
    }
    if !cert.var_sorts.windows(2).all(|w| w[0].0 < w[1].0) {
        return Err(EGraphVerifyError::NonCanonicalVarSortTable);
    }
    let mut secret_vars: FastHashSet<u32> = cert.secret_vars.iter().copied().collect();
    secret_vars.extend(policy.required_secret_vars.iter().copied());

    let mut var_sorts: FastHashMap<u32, CertSort> = FastHashMap::default();
    for &(v, s) in &cert.var_sorts {
        var_sorts.insert(v, s);
    }
    for &(v, req) in &policy.required_var_sorts {
        if let Some(&prev) = var_sorts.get(&v)
            && unify_sorts(prev, req).is_none()
        {
            return Err(EGraphVerifyError::SortMismatch {
                step: 0,
                lhs: CertTermId(0),
                rhs: CertTermId(0),
            });
        }
        if req != CertSort::Opaque {
            var_sorts.insert(v, req);
        }
    }
    Ok((secret_vars, var_sorts))
}

fn validate_node_arity(idx: usize, node: &CertNode) -> Result<(), EGraphVerifyError> {
    let bad = match node {
        CertNode::AcMulti(_, args) => args.is_empty() || args.len() > MAX_CERT_ARITY,
        CertNode::Op { args, .. } => args.len() > MAX_CERT_ARITY,
        _ => false,
    };
    if bad {
        return Err(EGraphVerifyError::MalformedTermArena {
            term: CertTermId(idx as u32),
        });
    }
    Ok(())
}

fn constrain_var_sort(
    terms: &[CertNode],
    tid: CertTermId,
    req: CertSort,
    var_sorts: &mut FastHashMap<u32, CertSort>,
) -> Result<(), EGraphVerifyError> {
    if req == CertSort::Opaque {
        return Ok(());
    }
    if let CertNode::Var(v) = terms[tid.0 as usize] {
        if let Some(&cur) = var_sorts.get(&v) {
            if unify_sorts(cur, req).is_none() {
                return Err(EGraphVerifyError::SortMismatch {
                    step: 0,
                    lhs: tid,
                    rhs: tid,
                });
            }
            if cur == CertSort::Opaque {
                var_sorts.insert(v, req);
            }
        } else {
            var_sorts.insert(v, req);
        }
    }
    Ok(())
}

#[inline]
fn sort_err(lhs: CertTermId, rhs: CertTermId) -> EGraphVerifyError {
    EGraphVerifyError::SortMismatch { step: 0, lhs, rhs }
}

fn require_sort(
    me: CertTermId,
    child: CertTermId,
    req: CertSort,
    terms: &[CertNode],
    sorts: &[CertSort],
    var_sorts: &mut FastHashMap<u32, CertSort>,
) -> Result<(), EGraphVerifyError> {
    if unify_sorts(sorts[child.0 as usize], req).is_none() {
        return Err(sort_err(me, child));
    }
    constrain_var_sort(terms, child, req, var_sorts)
}

fn unify_pair(
    me: CertTermId,
    a: CertTermId,
    b: CertTermId,
    must_be_numeric: bool,
    terms: &[CertNode],
    sorts: &[CertSort],
    var_sorts: &mut FastHashMap<u32, CertSort>,
) -> Result<CertSort, EGraphVerifyError> {
    let Some(u) = unify_sorts(sorts[a.0 as usize], sorts[b.0 as usize]) else {
        return Err(sort_err(me, b));
    };
    if must_be_numeric && u != CertSort::Opaque && !u.is_numeric() {
        return Err(sort_err(me, a));
    }
    constrain_var_sort(terms, a, u, var_sorts)?;
    constrain_var_sort(terms, b, u, var_sorts)?;
    Ok(u)
}

fn infer_node_sort(
    idx: usize,
    terms: &[CertNode],
    sorts: &[CertSort],
    var_sorts: &mut FastHashMap<u32, CertSort>,
) -> Result<CertSort, EGraphVerifyError> {
    let me = CertTermId(idx as u32);
    match &terms[idx] {
        CertNode::ConstInt(_) => Ok(CertSort::Int),
        CertNode::ConstRat(_) => Ok(CertSort::Rat),
        CertNode::ConstF64(_) => Ok(CertSort::F64),
        CertNode::ConstF32(_) => Ok(CertSort::F32),
        CertNode::ConstBool(_) => Ok(CertSort::Bool),
        CertNode::Var(v) => Ok(var_sorts.get(v).copied().unwrap_or(CertSort::Opaque)),
        CertNode::Unary(op, a) => infer_unary_sort(me, *op, *a, terms, sorts, var_sorts),
        CertNode::Binary(op, a, b) => infer_binary_sort(me, *op, *a, *b, terms, sorts, var_sorts),
        CertNode::AcMulti(op, args) => infer_ac_sort(me, *op, args, terms, sorts, var_sorts),
        CertNode::CtSelect {
            cond,
            then_val,
            else_val,
        } => {
            require_sort(me, *cond, CertSort::Bool, terms, sorts, var_sorts)?;
            unify_pair(me, *then_val, *else_val, false, terms, sorts, var_sorts)
        }
        CertNode::Op { tag, args } if is_ieee_op_tag(*tag) => {
            let mut acc = CertSort::Opaque;
            for &c in args {
                let cs = sorts[c.0 as usize];
                if cs != CertSort::Opaque && !cs.is_float() {
                    return Err(sort_err(me, c));
                }
                let Some(next) = unify_sorts(acc, cs) else {
                    return Err(sort_err(me, c));
                };
                acc = next;
            }
            let target = if acc == CertSort::F32 {
                CertSort::F32
            } else {
                CertSort::F64
            };
            for &c in args {
                constrain_var_sort(terms, c, target, var_sorts)?;
            }
            Ok(target)
        }
        CertNode::Op { .. } => Ok(CertSort::Opaque),
    }
}

fn infer_unary_sort(
    me: CertTermId,
    op: CertUnaryOp,
    a: CertTermId,
    terms: &[CertNode],
    sorts: &[CertSort],
    var_sorts: &mut FastHashMap<u32, CertSort>,
) -> Result<CertSort, EGraphVerifyError> {
    let sa = sorts[a.0 as usize];
    match op {
        CertUnaryOp::Not => {
            require_sort(me, a, CertSort::Bool, terms, sorts, var_sorts)?;
            Ok(CertSort::Bool)
        }
        CertUnaryOp::BitNot => {
            require_sort(me, a, CertSort::Int, terms, sorts, var_sorts)?;
            Ok(CertSort::Int)
        }
        CertUnaryOp::Neg | CertUnaryOp::Abs => {
            if sa != CertSort::Opaque && !sa.is_numeric() {
                return Err(sort_err(me, a));
            }
            Ok(sa)
        }
        CertUnaryOp::Exp | CertUnaryOp::Log | CertUnaryOp::Sin | CertUnaryOp::Cos => {
            if sa != CertSort::Opaque && !sa.is_float() {
                return Err(sort_err(me, a));
            }
            let target = if sa == CertSort::F32 {
                CertSort::F32
            } else {
                CertSort::F64
            };
            constrain_var_sort(terms, a, target, var_sorts)?;
            Ok(target)
        }
        CertUnaryOp::Wipe => Ok(sa),
    }
}

fn infer_binary_sort(
    me: CertTermId,
    op: CertBinOp,
    a: CertTermId,
    b: CertTermId,
    terms: &[CertNode],
    sorts: &[CertSort],
    var_sorts: &mut FastHashMap<u32, CertSort>,
) -> Result<CertSort, EGraphVerifyError> {
    match op {
        CertBinOp::Mod | CertBinOp::Pow | CertBinOp::Shl | CertBinOp::Shr => {
            require_sort(me, a, CertSort::Int, terms, sorts, var_sorts)?;
            require_sort(me, b, CertSort::Int, terms, sorts, var_sorts)?;
            Ok(CertSort::Int)
        }
        CertBinOp::Sub | CertBinOp::Div => unify_pair(me, a, b, true, terms, sorts, var_sorts),
        CertBinOp::Eq | CertBinOp::Ne => {
            unify_pair(me, a, b, false, terms, sorts, var_sorts)?;
            Ok(CertSort::Bool)
        }
        CertBinOp::Lt | CertBinOp::Le | CertBinOp::Gt | CertBinOp::Ge => {
            unify_pair(me, a, b, true, terms, sorts, var_sorts)?;
            Ok(CertSort::Bool)
        }
    }
}

fn infer_ac_sort(
    me: CertTermId,
    op: CertAcOp,
    args: &[CertTermId],
    terms: &[CertNode],
    sorts: &[CertSort],
    var_sorts: &mut FastHashMap<u32, CertSort>,
) -> Result<CertSort, EGraphVerifyError> {
    let mut acc = match op {
        CertAcOp::BitAnd | CertAcOp::BitOr | CertAcOp::BitXor => CertSort::Int,
        CertAcOp::And | CertAcOp::Or => CertSort::Bool,
        _ => CertSort::Opaque,
    };
    for &c in args {
        let cs = sorts[c.0 as usize];
        let Some(next) = unify_sorts(acc, cs) else {
            return Err(sort_err(me, c));
        };
        acc = next;
    }
    if matches!(
        op,
        CertAcOp::Add | CertAcOp::Mul | CertAcOp::Min | CertAcOp::Max
    ) && acc != CertSort::Opaque
        && !acc.is_numeric()
    {
        return Err(sort_err(me, args[0]));
    }
    for &c in args {
        constrain_var_sort(terms, c, acc, var_sorts)?;
    }
    Ok(acc)
}

fn node_totality(
    terms: &[CertNode],
    node: &CertNode,
    child_tot: TotalityFact,
    is_float: bool,
) -> TotalityFact {
    if child_tot == TotalityFact::MayFault {
        return TotalityFact::MayFault;
    }
    match node {
        CertNode::Binary(CertBinOp::Div, _, b) => {
            if is_float {
                return TotalityFact::Total;
            }
            match &terms[b.0 as usize] {
                CertNode::ConstInt(k) if !k.is_zero() => TotalityFact::Total,
                CertNode::ConstRat(r) if !r.is_zero() => TotalityFact::Total,
                _ => TotalityFact::MayFault,
            }
        }
        CertNode::Binary(CertBinOp::Mod, _, b) => match &terms[b.0 as usize] {
            CertNode::ConstInt(k) if k.is_positive() => TotalityFact::Total,
            _ => TotalityFact::MayFault,
        },
        CertNode::Binary(CertBinOp::Shr, _, b) => match &terms[b.0 as usize] {
            CertNode::ConstInt(k) if *k >= Int::zero() => TotalityFact::Total,
            _ => TotalityFact::MayFault,
        },
        CertNode::Binary(CertBinOp::Shl | CertBinOp::Pow, _, b) => match &terms[b.0 as usize] {
            CertNode::ConstInt(k) if k.to_i64().is_some_and(|n| (0..=64).contains(&n)) => {
                TotalityFact::Total
            }
            _ => TotalityFact::MayFault,
        },
        CertNode::Op { tag, .. } if !is_ieee_op_tag(*tag) => TotalityFact::MayFault,
        _ => TotalityFact::Total,
    }
}

fn derive_term_facts(
    cert: &EGraphCert,
    secret_var_set: &FastHashSet<u32>,
    sort: &mut [CertSort],
    var_sorts: &mut FastHashMap<u32, CertSort>,
) -> Result<TermAnalysis, EGraphVerifyError> {
    let n = cert.terms.len();
    let mut secret = vec![SecretTaint::Public; n];
    for &sr in &cert.secret_roots {
        secret[sr.0 as usize] = SecretTaint::Secret;
    }
    let mut totality = vec![TotalityFact::Total; n];
    let mut float_tainted = vec![false; n];
    let mut may_be_nan_or_inf = vec![false; n];
    let mut has_wipe = vec![false; n];

    for (idx, node) in cert.terms.iter().enumerate() {
        sort[idx] = infer_node_sort(idx, &cert.terms, sort, var_sorts)?;
        let mut c_sec = if matches!(node, CertNode::Var(v) if secret_var_set.contains(v)) {
            SecretTaint::Secret
        } else {
            secret[idx]
        };
        let mut c_tot = TotalityFact::Total;
        let mut c_flt = sort[idx].is_float()
            || matches!(
                node,
                CertNode::ConstF64(_)
                    | CertNode::ConstF32(_)
                    | CertNode::Unary(
                        CertUnaryOp::Exp | CertUnaryOp::Log | CertUnaryOp::Sin | CertUnaryOp::Cos,
                        _,
                    )
            )
            || matches!(node, CertNode::Op { tag, .. } if is_ieee_op_tag(*tag));
        let mut c_nonfin = match node {
            CertNode::ConstF64(f) => !f.is_finite(),
            CertNode::ConstF32(f) => !f.is_finite(),
            CertNode::Unary(CertUnaryOp::Exp | CertUnaryOp::Log, _) => true,
            CertNode::Op { tag, .. } if *tag == TAG_IEEE_FDIV => true,
            _ => false,
        };
        let mut c_wipe = matches!(node, CertNode::Unary(CertUnaryOp::Wipe, _));

        node.for_each_child(|c| {
            let ci = c.0 as usize;
            c_sec = c_sec.join(secret[ci]);
            c_tot = c_tot.join(totality[ci]);
            c_flt |= float_tainted[ci];
            c_nonfin |= may_be_nan_or_inf[ci];
            c_wipe |= has_wipe[ci];
        });
        if matches!(node, CertNode::Binary(CertBinOp::Div, _, _)) && c_flt {
            c_nonfin = true;
        }
        secret[idx] = c_sec;
        totality[idx] = node_totality(&cert.terms, node, c_tot, c_flt);
        float_tainted[idx] = c_flt;
        may_be_nan_or_inf[idx] = c_nonfin;
        has_wipe[idx] = c_wipe;
    }

    Ok(TermAnalysis {
        sort: sort.to_vec(),
        totality,
        secret,
        float_tainted,
        may_be_nan_or_inf,
        has_wipe,
    })
}

/// Validates term arena post-ordering, arities, carrier sort consistency,
/// fault totality, `@cryptosafe` secret taint, IEEE float taint, finite-float
/// safety, and `Wipe` barriers in strictly `O(|terms|)` time.
pub(crate) fn analyze_and_validate_terms(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
) -> Result<TermAnalysis, EGraphVerifyError> {
    let (secret_var_set, mut var_sorts) = validate_tables(cert, policy)?;
    let n = cert.terms.len();
    let mut sort = vec![CertSort::Opaque; n];

    // Pass 1: validate strict post-order acyclicity, arity, and infer/check sorts.
    for (idx, node) in cert.terms.iter().enumerate() {
        validate_node_arity(idx, node)?;
        let mut child_bad = false;
        node.for_each_child(|c| {
            if (c.0 as usize) >= idx {
                child_bad = true;
            }
        });
        if child_bad {
            return Err(EGraphVerifyError::MalformedTermArena {
                term: CertTermId(idx as u32),
            });
        }
        sort[idx] = infer_node_sort(idx, &cert.terms, &sort, &mut var_sorts)?;
    }

    // Pass 2: re-check sorts with finalized var_sorts and derive totality/taint/finiteness.
    derive_term_facts(cert, &secret_var_set, &mut sort, &mut var_sorts)
}
