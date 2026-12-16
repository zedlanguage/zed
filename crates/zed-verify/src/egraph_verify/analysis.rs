#![forbid(unsafe_code)]

//! Iterative carrier-sort, totality, IEEE float-taint, finite-float, and
//! monotone e-class union-find analysis for [`super::EGraphCert`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;

use super::MAX_CERT_ARITY;
use super::error::EGraphVerifyError;
use super::policy::{BoundSorts, VerifyPolicy};
use super::term::{
    CertAcOp, CertBinOp, CertNode, CertSort, CertTermId, CertUnaryOp, SecretTaint, TotalityFact,
};
use super::types::EGraphCert;
pub(crate) use super::uf::{EClassUnionFind, unify_sorts};
use super::uf::{SortUnionFind, sort_err};

const TAG_IEEE_FADD: u32 = 0x1001;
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
    bound: &BoundSorts<'_>,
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

    let mut var_sorts: FastHashMap<u32, CertSort> = cert.var_sorts.iter().copied().collect();
    for &(v, req) in &policy.required_var_sorts {
        if var_sorts
            .get(&v)
            .is_some_and(|&prev| unify_sorts(prev, req).is_none())
        {
            return Err(sort_err(CertTermId(0), CertTermId(0)));
        }
        if req != CertSort::Opaque {
            var_sorts.insert(v, req);
        }
    }
    for (&v, s) in &mut var_sorts {
        if let Some(&req) = bound.param_sorts.get(v as usize) {
            if unify_sorts(*s, req).is_none() {
                return Err(sort_err(CertTermId(0), CertTermId(0)));
            }
            if req != CertSort::Opaque {
                *s = req;
            }
        }
    }
    Ok((secret_vars, var_sorts))
}

fn constrain_node_sorts(
    idx: usize,
    node: &CertNode,
    bound: &BoundSorts<'_>,
    suf: &mut SortUnionFind,
    var_slots: &mut FastHashMap<u32, usize>,
) -> Result<(), EGraphVerifyError> {
    let me = CertTermId(idx as u32);
    match node {
        CertNode::ConstInt(_) => suf.set_exact(idx, CertSort::Int, me, me),
        CertNode::ConstRat(_) => suf.set_exact(idx, CertSort::Rat, me, me),
        CertNode::ConstF64(_) => suf.set_exact(idx, CertSort::F64, me, me),
        CertNode::ConstF32(_) => suf.set_exact(idx, CertSort::F32, me, me),
        CertNode::ConstBool(_) => suf.set_exact(idx, CertSort::Bool, me, me),
        CertNode::Var(v) => {
            let slot = *var_slots.entry(*v).or_insert_with(|| {
                let s = bound
                    .param_sorts
                    .get(*v as usize)
                    .copied()
                    .unwrap_or(CertSort::Opaque);
                suf.push_slot(s)
            });
            suf.union(idx, slot, me, me)
        }
        CertNode::Unary(op, a) => {
            let ai = a.0 as usize;
            match op {
                CertUnaryOp::Not => suf.set_exact_all(idx, &[*a], CertSort::Bool, me),
                CertUnaryOp::BitNot => suf.set_exact_all(idx, &[*a], CertSort::Int, me),
                CertUnaryOp::Neg | CertUnaryOp::Abs => {
                    suf.set_class(idx, CertSort::Opaque, (true, false), (me, *a))?;
                    suf.union(idx, ai, me, *a)
                }
                CertUnaryOp::Exp | CertUnaryOp::Log | CertUnaryOp::Sin | CertUnaryOp::Cos => {
                    suf.set_class(idx, CertSort::Opaque, (false, true), (me, *a))?;
                    suf.union(idx, ai, me, *a)
                }
                CertUnaryOp::Wipe => suf.union(idx, ai, me, *a),
            }
        }
        CertNode::Binary(op, a, b) => constrain_binary_sort(idx, me, *op, *a, *b, suf),
        CertNode::AcMulti(op, args) => constrain_ac_sort(idx, me, *op, args, suf),
        CertNode::CtSelect {
            cond,
            then_val,
            else_val,
        } => {
            suf.set_exact(cond.0 as usize, CertSort::Bool, me, *cond)?;
            suf.union(idx, then_val.0 as usize, me, *then_val)?;
            suf.union(idx, else_val.0 as usize, me, *else_val)
        }
        CertNode::Op { tag, args } if is_ieee_op_tag(*tag) => {
            suf.set_class(idx, CertSort::Opaque, (false, true), (me, me))?;
            for &c in args {
                suf.union(idx, c.0 as usize, me, c)?;
            }
            Ok(())
        }
        CertNode::Op { tag, args } => constrain_bound_op(idx, me, *tag, args, bound, suf),
    }
}

fn constrain_bound_op(
    idx: usize,
    me: CertTermId,
    tag: u32,
    args: &[CertTermId],
    bound: &BoundSorts<'_>,
    suf: &mut SortUnionFind,
) -> Result<(), EGraphVerifyError> {
    let Some((arg_sorts, ret_sort)) = bound.op_sigs.and_then(|m| m.get(&tag)) else {
        return Ok(());
    };
    if args.len() != arg_sorts.len() {
        return Err(EGraphVerifyError::MalformedTermArena { term: me });
    }
    suf.set_exact(idx, *ret_sort, me, me)?;
    for (&c, &asort) in args.iter().zip(arg_sorts.iter()) {
        suf.set_exact(c.0 as usize, asort, me, c)?;
    }
    Ok(())
}

fn constrain_binary_sort(
    idx: usize,
    me: CertTermId,
    op: CertBinOp,
    a: CertTermId,
    b: CertTermId,
    suf: &mut SortUnionFind,
) -> Result<(), EGraphVerifyError> {
    let (ai, bi) = (a.0 as usize, b.0 as usize);
    match op {
        CertBinOp::Mod | CertBinOp::Pow | CertBinOp::Shl | CertBinOp::Shr => {
            suf.set_exact_all(idx, &[a, b], CertSort::Int, me)
        }
        CertBinOp::Sub | CertBinOp::Div => {
            suf.set_class(idx, CertSort::Opaque, (true, false), (me, a))?;
            suf.union(idx, ai, me, a)?;
            suf.union(idx, bi, me, b)
        }
        CertBinOp::Eq | CertBinOp::Ne => {
            suf.set_exact(idx, CertSort::Bool, me, me)?;
            suf.union(ai, bi, me, b)
        }
        CertBinOp::Lt | CertBinOp::Le | CertBinOp::Gt | CertBinOp::Ge => {
            suf.set_exact(idx, CertSort::Bool, me, me)?;
            suf.set_class(ai, CertSort::Opaque, (true, false), (me, a))?;
            suf.union(ai, bi, me, b)
        }
    }
}

fn constrain_ac_sort(
    idx: usize,
    me: CertTermId,
    op: CertAcOp,
    args: &[CertTermId],
    suf: &mut SortUnionFind,
) -> Result<(), EGraphVerifyError> {
    match op {
        CertAcOp::BitAnd | CertAcOp::BitOr | CertAcOp::BitXor => {
            suf.set_exact_all(idx, args, CertSort::Int, me)
        }
        CertAcOp::And | CertAcOp::Or => suf.set_exact_all(idx, args, CertSort::Bool, me),
        CertAcOp::Add | CertAcOp::Mul | CertAcOp::Min | CertAcOp::Max => {
            suf.set_class(idx, CertSort::Opaque, (true, false), (me, args[0]))?;
            for &c in args {
                suf.union(idx, c.0 as usize, me, c)?;
            }
            Ok(())
        }
        CertAcOp::SetUnion | CertAcOp::SetInter => {
            for &c in args {
                suf.union(idx, c.0 as usize, me, c)?;
            }
            Ok(())
        }
    }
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

fn initial_float_flags(node: &CertNode, node_sort: CertSort) -> (bool, bool) {
    let flt = node_sort.is_float()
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
    let nonfin = match node {
        CertNode::ConstF64(f) => !f.is_finite(),
        CertNode::ConstF32(f) => !f.is_finite(),
        CertNode::Var(_) => node_sort.is_float(),
        CertNode::Unary(CertUnaryOp::Exp | CertUnaryOp::Log, _) => true,
        CertNode::Op { .. } => flt,
        _ => false,
    };
    (flt, nonfin)
}

fn derive_term_facts(
    cert: &EGraphCert,
    secret_var_set: &FastHashSet<u32>,
    cryptosafe_param_count: u32,
    sort: Vec<CertSort>,
) -> TermAnalysis {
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
        let mut c_sec = if matches!(
            node,
            CertNode::Var(v) if secret_var_set.contains(v) || *v < cryptosafe_param_count
        ) {
            SecretTaint::Secret
        } else {
            secret[idx]
        };
        let mut c_tot = TotalityFact::Total;
        let (mut c_flt, mut c_nonfin) = initial_float_flags(node, sort[idx]);
        let mut c_wipe = matches!(node, CertNode::Unary(CertUnaryOp::Wipe, _));

        node.for_each_child(|c| {
            let ci = c.0 as usize;
            c_sec = c_sec.join(secret[ci]);
            c_tot = c_tot.join(totality[ci]);
            c_flt |= float_tainted[ci];
            c_nonfin |= may_be_nan_or_inf[ci];
            c_wipe |= has_wipe[ci];
        });
        if c_flt
            && matches!(
                node,
                CertNode::Binary(CertBinOp::Div | CertBinOp::Sub, _, _)
                    | CertNode::AcMulti(CertAcOp::Add | CertAcOp::Mul, _)
                    | CertNode::Op { .. }
            )
        {
            c_nonfin = true;
        }
        secret[idx] = c_sec;
        totality[idx] = node_totality(&cert.terms, node, c_tot, sort[idx].is_float());
        float_tainted[idx] = c_flt;
        may_be_nan_or_inf[idx] = c_nonfin;
        has_wipe[idx] = c_wipe;
    }

    TermAnalysis {
        sort,
        totality,
        secret,
        float_tainted,
        may_be_nan_or_inf,
        has_wipe,
    }
}

/// Validates term arena post-ordering, arities, carrier sort consistency,
/// fault totality, `@cryptosafe` secret taint, IEEE float taint, finite-float
/// safety, and `Wipe` barriers in strictly `O(|terms| α(|terms|))` time.
pub(crate) fn analyze_and_validate_terms(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
    bound: &BoundSorts<'_>,
) -> Result<TermAnalysis, EGraphVerifyError> {
    let (secret_var_set, var_sorts) = validate_tables(cert, policy, bound)?;
    let n = cert.terms.len();
    let mut suf = SortUnionFind::new(n);
    let mut var_slots: FastHashMap<u32, usize> = FastHashMap::default();
    for (&v, &s) in &var_sorts {
        var_slots.insert(v, suf.push_slot(s));
    }

    // Pass 1: validate strict post-order acyclicity, arity, and unify carrier sorts.
    for (idx, node) in cert.terms.iter().enumerate() {
        let mut bad = match node {
            CertNode::AcMulti(_, args) => args.is_empty() || args.len() > MAX_CERT_ARITY,
            CertNode::Op { args, .. } => args.len() > MAX_CERT_ARITY,
            _ => false,
        };
        node.for_each_child(|c| bad |= (c.0 as usize) >= idx);
        if bad {
            return Err(EGraphVerifyError::MalformedTermArena {
                term: CertTermId(idx as u32),
            });
        }
        constrain_node_sorts(idx, node, bound, &mut suf, &mut var_slots)?;
    }
    if let Some(req_root) = bound.root_sort {
        for root in [cert.initial_root, cert.final_root] {
            if (root.0 as usize) < n {
                suf.set_exact(root.0 as usize, req_root, root, root)?;
            }
        }
    }

    // Pass 2: resolve finalized component sorts and derive totality/taint/finiteness.
    let sort: Vec<CertSort> = (0..n).map(|idx| suf.resolve_sort(idx)).collect();
    Ok(derive_term_facts(
        cert,
        &secret_var_set,
        bound.cryptosafe_param_count,
        sort,
    ))
}
