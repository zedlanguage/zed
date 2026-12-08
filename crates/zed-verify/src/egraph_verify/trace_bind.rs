#![forbid(unsafe_code)]

//! Structural binding between `(before_module, after_module)` ZIR functions and
//! `(cert.initial_root, cert.final_root)` inside [`super::verify_egraph_cert_with_trace_order`].

use zed_hash::{Digest, FastHashMap};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, NodeKind, PrimOp, Purity, Region, ValueId, ZirModule, ZirType,
};

use super::codec::compute_term_dag_digest;
use super::error::{EGraphVerifyError, EGraphVerifyReport};
use super::policy::{BoundSorts, VerifyPolicy};
use super::replay::verify_egraph_cert_bound;
use super::term::{CertAcOp, CertBinOp, CertNode, CertSort, CertTermId, CertUnaryOp};
use super::types::EGraphCert;

const TAG_IEEE_FADD: u32 = 0x1001;
const TAG_IEEE_FSUB: u32 = 0x1002;
const TAG_IEEE_FMUL: u32 = 0x1003;
const TAG_IEEE_FDIV: u32 = 0x1004;
const TAG_IEEE_FNEG: u32 = 0x1005;
const TAG_IEEE_FABS: u32 = 0x1006;
const TAG_APPLY_BASE: u32 = 0x7000_0000;

struct LoweredFuncDag {
    raw_terms: Vec<CertNode>,
    raw_sorts: Vec<CertSort>,
    raw_root: CertTermId,
    flat_terms: Vec<CertNode>,
    flat_root: CertTermId,
    param_sorts: Vec<CertSort>,
    result_sort: CertSort,
}

impl LoweredFuncDag {
    fn raw_digest(&self) -> Option<Digest> {
        compute_term_dag_digest(&self.raw_terms, self.raw_root)
    }

    fn flat_digest(&self) -> Option<Digest> {
        compute_term_dag_digest(&self.flat_terms, self.flat_root)
    }

    fn matches_digest(&self, target: Digest) -> bool {
        self.raw_digest() == Some(target) || self.flat_digest() == Some(target)
    }
}

fn zir_type_to_cert_sort(ty: &ZirType) -> Option<CertSort> {
    match ty {
        ZirType::Int => Some(CertSort::Int),
        ZirType::Rat => Some(CertSort::Rat),
        ZirType::F64 => Some(CertSort::F64),
        ZirType::F32 => Some(CertSort::F32),
        ZirType::Bool => Some(CertSort::Bool),
        _ => None,
    }
}

fn checked_val_sort(module: &ZirModule, vid: ValueId) -> Option<CertSort> {
    let fact = module.edge_facts.get(vid.0 as usize)?;
    if fact.purity != Purity::Pure {
        return None;
    }
    zir_type_to_cert_sort(&fact.ty)
}

fn push_node(terms: &mut Vec<CertNode>, node: CertNode) -> CertTermId {
    let id = CertTermId(terms.len() as u32);
    terms.push(node);
    id
}

fn push_node_flattened(terms: &mut Vec<CertNode>, node: CertNode) -> CertTermId {
    match node {
        CertNode::AcMulti(op, args) => {
            let mut flat = Vec::with_capacity(args.len());
            for a in args {
                if let CertNode::AcMulti(child_op, child_args) = &terms[a.0 as usize]
                    && *child_op == op
                {
                    flat.extend_from_slice(child_args);
                } else {
                    flat.push(a);
                }
            }
            push_node(terms, CertNode::AcMulti(op, flat))
        }
        other => push_node(terms, other),
    }
}

fn lower_const(cv: &ConstVal, out_sort: CertSort) -> Option<CertNode> {
    match (cv, out_sort) {
        (ConstVal::Int(v), CertSort::Int) => Some(CertNode::ConstInt(v.clone())),
        (ConstVal::Rat(r), CertSort::Rat) => Some(CertNode::ConstRat(r.clone())),
        (ConstVal::F64(f), CertSort::F64) => Some(CertNode::ConstF64(*f)),
        (ConstVal::F32(f), CertSort::F32) => Some(CertNode::ConstF32(*f)),
        (ConstVal::Bool(b), CertSort::Bool) => Some(CertNode::ConstBool(*b)),
        _ => None,
    }
}

fn lower_prim_to_cert(
    op: PrimOp,
    args: &[CertTermId],
    in_sorts: &[CertSort],
    out_sort: CertSort,
    rhs_const: Option<&Int>,
) -> Option<CertNode> {
    let first = *in_sorts.first()?;
    if !in_sorts.iter().all(|&s| s == first) {
        return None;
    }
    if first.is_float() {
        if out_sort != first {
            return None;
        }
        let tag = match (op, args.len()) {
            (PrimOp::Add, 2) => TAG_IEEE_FADD,
            (PrimOp::Sub, 2) => TAG_IEEE_FSUB,
            (PrimOp::Mul, 2) => TAG_IEEE_FMUL,
            (PrimOp::Div, 2) => TAG_IEEE_FDIV,
            (PrimOp::Neg, 1) => TAG_IEEE_FNEG,
            (PrimOp::Abs, 1) => TAG_IEEE_FABS,
            _ => return None,
        };
        return Some(CertNode::Op {
            tag,
            args: args.to_vec(),
        });
    }
    if first == CertSort::Bool {
        if out_sort != CertSort::Bool {
            return None;
        }
        return match (op, args) {
            (PrimOp::Not, &[a]) => Some(CertNode::Unary(CertUnaryOp::Not, a)),
            (PrimOp::And, &[a, b]) => Some(CertNode::AcMulti(CertAcOp::And, vec![a, b])),
            (PrimOp::Or, &[a, b]) => Some(CertNode::AcMulti(CertAcOp::Or, vec![a, b])),
            (PrimOp::Eq, &[a, b]) => Some(CertNode::Binary(CertBinOp::Eq, a, b)),
            (PrimOp::Ne, &[a, b]) => Some(CertNode::Binary(CertBinOp::Ne, a, b)),
            _ => None,
        };
    }
    if first == CertSort::Int {
        return lower_int_prim_to_cert(op, args, out_sort, rhs_const);
    }
    None
}

fn lower_int_prim_to_cert(
    op: PrimOp,
    args: &[CertTermId],
    out_sort: CertSort,
    rhs_const: Option<&Int>,
) -> Option<CertNode> {
    let shift_ok = || {
        rhs_const
            .and_then(Int::to_i64)
            .is_some_and(|n| (0..=64).contains(&n))
    };
    match (op, args, out_sort) {
        (PrimOp::Neg, &[a], CertSort::Int) => Some(CertNode::Unary(CertUnaryOp::Neg, a)),
        (PrimOp::Abs, &[a], CertSort::Int) => Some(CertNode::Unary(CertUnaryOp::Abs, a)),
        (PrimOp::BitNot, &[a], CertSort::Int) => Some(CertNode::Unary(CertUnaryOp::BitNot, a)),
        (PrimOp::Add, &[a, b], CertSort::Int) => Some(CertNode::AcMulti(CertAcOp::Add, vec![a, b])),
        (PrimOp::Mul, &[a, b], CertSort::Int) => Some(CertNode::AcMulti(CertAcOp::Mul, vec![a, b])),
        (PrimOp::BitAnd, &[a, b], CertSort::Int) => {
            Some(CertNode::AcMulti(CertAcOp::BitAnd, vec![a, b]))
        }
        (PrimOp::BitOr, &[a, b], CertSort::Int) => {
            Some(CertNode::AcMulti(CertAcOp::BitOr, vec![a, b]))
        }
        (PrimOp::BitXor, &[a, b], CertSort::Int) => {
            Some(CertNode::AcMulti(CertAcOp::BitXor, vec![a, b]))
        }
        (PrimOp::Sub, &[a, b], CertSort::Int) => Some(CertNode::Binary(CertBinOp::Sub, a, b)),
        (PrimOp::Div, &[a, b], CertSort::Int) if rhs_const.is_some_and(|k| !k.is_zero()) => {
            Some(CertNode::Binary(CertBinOp::Div, a, b))
        }
        (PrimOp::Mod, &[a, b], CertSort::Int) if rhs_const.is_some_and(Int::is_positive) => {
            Some(CertNode::Binary(CertBinOp::Mod, a, b))
        }
        (PrimOp::Shr, &[a, b], CertSort::Int) if rhs_const.is_some_and(|k| *k >= Int::zero()) => {
            Some(CertNode::Binary(CertBinOp::Shr, a, b))
        }
        (PrimOp::Shl, &[a, b], CertSort::Int) if shift_ok() => {
            Some(CertNode::Binary(CertBinOp::Shl, a, b))
        }
        (PrimOp::Pow, &[a, b], CertSort::Int) if shift_ok() => {
            Some(CertNode::Binary(CertBinOp::Pow, a, b))
        }
        (PrimOp::Eq, &[a, b], CertSort::Bool) => Some(CertNode::Binary(CertBinOp::Eq, a, b)),
        (PrimOp::Ne, &[a, b], CertSort::Bool) => Some(CertNode::Binary(CertBinOp::Ne, a, b)),
        (PrimOp::Lt, &[a, b], CertSort::Bool) => Some(CertNode::Binary(CertBinOp::Lt, a, b)),
        (PrimOp::Le, &[a, b], CertSort::Bool) => Some(CertNode::Binary(CertBinOp::Le, a, b)),
        (PrimOp::Gt, &[a, b], CertSort::Bool) => Some(CertNode::Binary(CertBinOp::Gt, a, b)),
        (PrimOp::Ge, &[a, b], CertSort::Bool) => Some(CertNode::Binary(CertBinOp::Ge, a, b)),
        _ => None,
    }
}

fn lower_region_node(
    module: &ZirModule,
    nid: zed_zir::NodeId,
    out_vid: ValueId,
    out_sort: CertSort,
    val_map: &FastHashMap<ValueId, (CertTermId, CertTermId, CertSort)>,
    const_ints: &mut FastHashMap<ValueId, Int>,
) -> Option<(CertNode, CertNode)> {
    let node = module.nodes.get(nid)?;
    match node.kind {
        NodeKind::Const(cid) => {
            let cv = module.consts.get(cid)?;
            if let ConstVal::Int(v) = cv {
                const_ints.insert(out_vid, v.clone());
            }
            let cn = lower_const(cv, out_sort)?;
            Some((cn.clone(), cn))
        }
        NodeKind::Prim(op) => {
            let ins = module.node_inputs(nid)?;
            let mut r_args = Vec::with_capacity(ins.len());
            let mut f_args = Vec::with_capacity(ins.len());
            let mut in_sorts = Vec::with_capacity(ins.len());
            for &iv in ins {
                let &(ra, fa, s) = val_map.get(&iv)?;
                r_args.push(ra);
                f_args.push(fa);
                in_sorts.push(s);
            }
            let rhs_c = ins.get(1).and_then(|iv| const_ints.get(iv));
            let rn = lower_prim_to_cert(op, &r_args, &in_sorts, out_sort, rhs_c)?;
            let fn_ = lower_prim_to_cert(op, &f_args, &in_sorts, out_sort, rhs_c)?;
            Some((rn, fn_))
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            let ins = module.node_inputs(nid)?;
            let mut r_args = Vec::with_capacity(ins.len());
            let mut f_args = Vec::with_capacity(ins.len());
            for &iv in ins {
                let &(ra, fa, _) = val_map.get(&iv)?;
                r_args.push(ra);
                f_args.push(fa);
            }
            let tag = TAG_APPLY_BASE.checked_add(callee.0)?;
            Some((
                CertNode::Op { tag, args: r_args },
                CertNode::Op { tag, args: f_args },
            ))
        }
        _ => None,
    }
}

fn lower_region_to_cert_dag(module: &ZirModule, region: &Region) -> Option<LoweredFuncDag> {
    if region.results.len() != 1 {
        return None;
    }
    let mut raw_terms = Vec::new();
    let mut raw_sorts = Vec::new();
    let mut flat_terms = Vec::new();
    let mut val_map: FastHashMap<ValueId, (CertTermId, CertTermId, CertSort)> =
        FastHashMap::default();
    let mut const_ints: FastHashMap<ValueId, Int> = FastHashMap::default();
    let mut param_sorts = Vec::with_capacity(region.params.len());

    for (idx, &pvid) in region.params.iter().enumerate() {
        let sort = checked_val_sort(module, pvid)?;
        let slot = u32::try_from(idx).ok()?;
        let r_id = push_node(&mut raw_terms, CertNode::Var(slot));
        raw_sorts.push(sort);
        let f_id = push_node(&mut flat_terms, CertNode::Var(slot));
        val_map.insert(pvid, (r_id, f_id, sort));
        param_sorts.push(sort);
    }

    for &nid in &region.nodes {
        let outs = module.node_outputs(nid)?;
        if outs.len() != 1 {
            return None;
        }
        let out_vid = outs[0];
        let out_sort = checked_val_sort(module, out_vid)?;
        let (r_node, f_node) =
            lower_region_node(module, nid, out_vid, out_sort, &val_map, &mut const_ints)?;
        let r_id = push_node(&mut raw_terms, r_node);
        raw_sorts.push(out_sort);
        let f_id = push_node_flattened(&mut flat_terms, f_node);
        val_map.insert(out_vid, (r_id, f_id, out_sort));
    }

    let &(raw_root, flat_root, result_sort) = val_map.get(&region.results[0])?;
    Some(LoweredFuncDag {
        raw_terms,
        raw_sorts,
        raw_root,
        flat_terms,
        flat_root,
        param_sorts,
        result_sort,
    })
}

fn check_apply_frame_match(
    bf: &LoweredFuncDag,
    af: &LoweredFuncDag,
    init_d: Digest,
    fin_d: Digest,
) -> Option<CertSort> {
    if (bf.matches_digest(init_d) && af.matches_digest(fin_d))
        || (bf.matches_digest(fin_d) && af.matches_digest(init_d))
    {
        return Some(bf.result_sort);
    }
    let (
        CertNode::Op {
            tag: tb,
            args: b_args,
        },
        CertNode::Op {
            tag: ta,
            args: a_args,
        },
    ) = (
        &bf.raw_terms[bf.raw_root.0 as usize],
        &af.raw_terms[af.raw_root.0 as usize],
    )
    else {
        return None;
    };
    if *tb < TAG_APPLY_BASE || tb != ta || b_args.len() != a_args.len() {
        return None;
    }
    let mut matched_sort: Option<CertSort> = None;
    for (&ba, &aa) in b_args.iter().zip(a_args.iter()) {
        let b_raw = compute_term_dag_digest(&bf.raw_terms, ba);
        let a_raw = compute_term_dag_digest(&af.raw_terms, aa);
        if b_raw == a_raw {
            continue;
        }
        let b_flat = compute_term_dag_digest(&bf.flat_terms, ba);
        let a_flat = compute_term_dag_digest(&af.flat_terms, aa);
        let b_is_init = b_raw == Some(init_d) || b_flat == Some(init_d);
        let a_is_fin = a_raw == Some(fin_d) || a_flat == Some(fin_d);
        let b_is_fin = b_raw == Some(fin_d) || b_flat == Some(fin_d);
        let a_is_init = a_raw == Some(init_d) || a_flat == Some(init_d);
        let b_sort = bf.raw_sorts[ba.0 as usize];
        let a_sort = af.raw_sorts[aa.0 as usize];
        if ((b_is_init && a_is_fin) || (b_is_fin && a_is_init))
            && b_sort == a_sort
            && matched_sort.is_none_or(|prev| prev == b_sort)
        {
            matched_sort = Some(b_sort);
        } else {
            return None;
        }
    }
    matched_sort
}

fn check_var_sorts_against_params(cert: &EGraphCert, param_sorts: &[CertSort]) -> bool {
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

fn reverify_cert_bound(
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

fn bind_err(reason: &'static str) -> EGraphVerifyError {
    EGraphVerifyError::ModuleBindingMismatch { reason }
}

type OpSigMap = FastHashMap<u32, (Vec<CertSort>, CertSort)>;

fn lower_module_pair(
    before_module: &ZirModule,
    after_module: &ZirModule,
) -> Result<(Vec<(LoweredFuncDag, LoweredFuncDag)>, OpSigMap), EGraphVerifyError> {
    let mut lowered = Vec::with_capacity(before_module.funcs.len());
    let mut op_sigs: OpSigMap = FastHashMap::default();
    for ((fid, bf), (_, af)) in before_module
        .funcs
        .iter_enumerated()
        .zip(after_module.funcs.iter_enumerated())
    {
        if bf.name != af.name || bf.exported != af.exported {
            return Err(bind_err(
                "function name or export visibility changed across rewrite",
            ));
        }
        let (Some(breg), Some(areg)) = (
            before_module.regions.get(bf.body),
            after_module.regions.get(af.body),
        ) else {
            return Err(bind_err("missing function body region"));
        };
        let (Some(b_dag), Some(a_dag)) = (
            lower_region_to_cert_dag(before_module, breg),
            lower_region_to_cert_dag(after_module, areg),
        ) else {
            return Err(bind_err(
                "function body could not be lowered to pure CertNode DAG",
            ));
        };
        if b_dag.param_sorts != a_dag.param_sorts || b_dag.result_sort != a_dag.result_sort {
            return Err(bind_err(
                "function parameter or result sorts changed across rewrite",
            ));
        }
        if let Some(tag) = TAG_APPLY_BASE.checked_add(fid.0) {
            op_sigs.insert(tag, (b_dag.param_sorts.clone(), b_dag.result_sort));
        }
        lowered.push((b_dag, a_dag));
    }
    Ok((lowered, op_sigs))
}

/// Structurally binds `before_module` and `after_module` to
/// `(cert.initial_root, cert.final_root)`, failing closed if any changed function
/// is not justified by the verified [`EGraphCert`] endpoints.
pub(crate) fn verify_module_cert_binding(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
    egraph: &EGraphVerifyReport,
    before_module: &ZirModule,
    after_module: &ZirModule,
) -> Result<EGraphVerifyReport, EGraphVerifyError> {
    if before_module.funcs.len() != after_module.funcs.len()
        || before_module.entry != after_module.entry
    {
        return Err(bind_err(
            "before and after modules differ in function count or entry point",
        ));
    }
    let (init_d, fin_d) = (egraph.initial_term_digest, egraph.final_term_digest);
    let (lowered, op_sigs) = lower_module_pair(before_module, after_module)?;
    let mut matched_report: Option<EGraphVerifyReport> = None;

    for (b_dag, a_dag) in &lowered {
        let same = b_dag.raw_digest().is_some() && b_dag.raw_digest() == a_dag.raw_digest();
        let Some(root_sort) = check_apply_frame_match(b_dag, a_dag, init_d, fin_d) else {
            if same {
                continue;
            }
            return Err(bind_err(
                "rewritten function does not match cert initial_root/final_root",
            ));
        };
        if !check_var_sorts_against_params(cert, &b_dag.param_sorts) {
            if same {
                continue;
            }
            return Err(bind_err(
                "cert var_sorts disagrees with rewritten function parameter types",
            ));
        }
        let rev = reverify_cert_bound(cert, policy, &b_dag.param_sorts, &op_sigs, root_sort);
        match rev {
            Ok(rep) => matched_report = Some(rep),
            Err(_) if same => {}
            Err(err) => return Err(err),
        }
    }

    matched_report.ok_or_else(|| {
        bind_err("no function in (before_module, after_module) binds cert endpoints")
    })
}
