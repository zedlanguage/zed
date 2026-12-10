#![forbid(unsafe_code)]

//! Structural binding between `(before_module, after_module)` ZIR functions and
//! `(cert.initial_root, cert.final_root)` inside [`super::verify_egraph_cert_with_trace_order`].

use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeKind, PrimOp, Purity, Region, ValueId, ZirModule, ZirType,
};

use super::codec::{
    check_after_refined_facts, check_var_sorts_against_params, compute_all_term_dag_digests,
    compute_typed_term_digests, edge_fact_sound_after, reverify_cert_bound,
    validate_direct_apply_sorts,
};
use super::error::{EGraphVerifyError, EGraphVerifyReport};
use super::policy::VerifyPolicy;
use super::term::{CertAcOp, CertBinOp, CertNode, CertSort, CertTermId, CertUnaryOp};
use super::trace_preserve::compute_all_flat_ac_digests;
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
    raw_digests: Vec<Digest>,
    flat_digests: Vec<Digest>,
    typed_digests: Vec<Digest>,
    refined_nodes: Vec<u32>,
    raw_root: CertTermId,
    param_sorts: Vec<CertSort>,
    result_sort: CertSort,
}

impl LoweredFuncDag {
    fn typed_digest(&self) -> Digest {
        self.typed_digests[self.raw_root.0 as usize]
    }
    fn node_matches(&self, idx: usize, (raw_t, flat_t): (Digest, Digest)) -> bool {
        self.raw_digests[idx] == raw_t || self.flat_digests[idx] == flat_t
    }
    fn matches_digest(&self, target: (Digest, Digest)) -> bool {
        self.node_matches(self.raw_root.0 as usize, target)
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
    (fact.purity == Purity::Pure)
        .then(|| zir_type_to_cert_sort(&fact.ty))
        .flatten()
}

fn push_node(terms: &mut Vec<CertNode>, node: CertNode) -> CertTermId {
    let id = CertTermId(terms.len() as u32);
    terms.push(node);
    id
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
    val_map: &FastHashMap<ValueId, (CertTermId, CertSort)>,
    const_ints: &mut FastHashMap<ValueId, Int>,
) -> Option<CertNode> {
    let node = module.nodes.get(nid)?;
    match node.kind {
        NodeKind::Const(cid) => {
            let cv = module.consts.get(cid)?;
            if let ConstVal::Int(v) = cv {
                const_ints.insert(out_vid, v.clone());
            }
            lower_const(cv, out_sort)
        }
        NodeKind::Prim(op) => {
            let ins = module.node_inputs(nid)?;
            let mut r_args = Vec::with_capacity(ins.len());
            let mut in_sorts = Vec::with_capacity(ins.len());
            for &iv in ins {
                let &(ra, s) = val_map.get(&iv)?;
                r_args.push(ra);
                in_sorts.push(s);
            }
            let rhs_c = ins.get(1).and_then(|iv| const_ints.get(iv));
            lower_prim_to_cert(op, &r_args, &in_sorts, out_sort, rhs_c)
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            let ins = module.node_inputs(nid)?;
            let mut r_args = Vec::with_capacity(ins.len());
            for &iv in ins {
                let &(ra, _) = val_map.get(&iv)?;
                r_args.push(ra);
            }
            let tag = TAG_APPLY_BASE.checked_add(callee.0)?;
            Some(CertNode::Op { tag, args: r_args })
        }
        _ => None,
    }
}

fn lower_region_to_cert_dag(module: &ZirModule, region: &Region) -> Option<LoweredFuncDag> {
    if region.results.len() != 1 {
        return None;
    }
    let mut raw_terms = Vec::with_capacity(region.params.len() + region.nodes.len());
    let mut raw_sorts = Vec::with_capacity(region.params.len() + region.nodes.len());
    let mut raw_vids = Vec::with_capacity(region.params.len() + region.nodes.len());
    let mut val_map: FastHashMap<ValueId, (CertTermId, CertSort)> = FastHashMap::default();
    let mut const_ints: FastHashMap<ValueId, Int> = FastHashMap::default();
    let mut param_sorts = Vec::with_capacity(region.params.len());

    for (idx, &pvid) in region.params.iter().enumerate() {
        let sort = checked_val_sort(module, pvid)?;
        let slot = u32::try_from(idx).ok()?;
        let r_id = push_node(&mut raw_terms, CertNode::Var(slot));
        raw_sorts.push(sort);
        raw_vids.push(pvid);
        val_map.insert(pvid, (r_id, sort));
        param_sorts.push(sort);
    }

    for &nid in &region.nodes {
        let outs = module.node_outputs(nid)?;
        if outs.len() != 1 {
            return None;
        }
        let out_vid = outs[0];
        let out_sort = checked_val_sort(module, out_vid)?;
        let r_node = lower_region_node(module, nid, out_vid, out_sort, &val_map, &mut const_ints)?;
        let r_id = push_node(&mut raw_terms, r_node);
        raw_sorts.push(out_sort);
        raw_vids.push(out_vid);
        val_map.insert(out_vid, (r_id, out_sort));
    }

    let &(raw_root, result_sort) = val_map.get(&region.results[0])?;
    let mut live = vec![false; raw_terms.len()];
    live[raw_root.0 as usize] = true;
    for idx in (0..raw_terms.len()).rev() {
        if live[idx] {
            raw_terms[idx].for_each_child(|c| live[c.0 as usize] = true);
        }
    }
    // Reject dead non-constant nodes (`Apply`, `Prim`, etc.); allow dead pure literal constants.
    if (param_sorts.len()..raw_terms.len()).any(|idx| {
        !live[idx]
            && !matches!(
                raw_terms[idx],
                CertNode::ConstInt(_)
                    | CertNode::ConstRat(_)
                    | CertNode::ConstF64(_)
                    | CertNode::ConstF32(_)
                    | CertNode::ConstBool(_)
            )
    }) {
        return None;
    }
    let raw_digests = compute_all_term_dag_digests(&raw_terms)?;
    let flat_digests = compute_all_flat_ac_digests(&raw_terms)?;
    let (typed_digests, refined_nodes) =
        compute_typed_term_digests(&raw_terms, &raw_digests, &raw_sorts, &raw_vids, module);
    Some(LoweredFuncDag {
        raw_terms,
        raw_sorts,
        raw_digests,
        flat_digests,
        typed_digests,
        refined_nodes,
        raw_root,
        param_sorts,
        result_sort,
    })
}

fn check_apply_frame_match(
    bf: &LoweredFuncDag,
    af: &LoweredFuncDag,
    init_d: (Digest, Digest),
    fin_d: (Digest, Digest),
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
        let (bi, ai) = (ba.0 as usize, aa.0 as usize);
        if bf.typed_digests[bi] == af.typed_digests[ai] {
            continue;
        }
        let ok = (bf.node_matches(bi, init_d) && af.node_matches(ai, fin_d))
            || (bf.node_matches(bi, fin_d) && af.node_matches(ai, init_d));
        let (b_sort, a_sort) = (bf.raw_sorts[bi], af.raw_sorts[ai]);
        if ok && b_sort == a_sort && matched_sort.unwrap_or(b_sort) == b_sort {
            matched_sort = Some(b_sort);
        } else {
            return None;
        }
    }
    matched_sort
}

fn bind_err(reason: &'static str) -> EGraphVerifyError {
    EGraphVerifyError::ModuleBindingMismatch { reason }
}

type OpSigMap = FastHashMap<u32, (Vec<CertSort>, CertSort)>;
type LoweredPair = (FuncId, LoweredFuncDag, LoweredFuncDag);

fn lower_module_pair(
    before_module: &ZirModule,
    after_module: &ZirModule,
) -> Result<(Vec<LoweredPair>, OpSigMap), EGraphVerifyError> {
    let mut lowered = Vec::with_capacity(before_module.funcs.len());
    let mut op_sigs: OpSigMap = FastHashMap::default();
    for ((fid, bf), (_, af)) in before_module
        .funcs
        .iter_enumerated()
        .zip(after_module.funcs.iter_enumerated())
    {
        if bf.name != af.name || bf.exported != af.exported {
            return Err(bind_err("function name or export visibility changed"));
        }
        let (Some(breg), Some(areg)) = (
            before_module.regions.get(bf.body),
            after_module.regions.get(af.body),
        ) else {
            return Err(bind_err("missing function body region"));
        };
        let facts_eq = breg.params.len() == areg.params.len()
            && breg.results.len() == areg.results.len()
            && breg
                .params
                .iter()
                .zip(&areg.params)
                .chain(breg.results.iter().zip(&areg.results))
                .all(|(bv, av)| {
                    edge_fact_sound_after(
                        before_module.edge_facts.get(bv.0 as usize),
                        after_module.edge_facts.get(av.0 as usize),
                    )
                });
        if !facts_eq {
            return Err(bind_err(
                "function parameter or result sorts or edge facts changed",
            ));
        }
        let (Some(b_dag), Some(a_dag)) = (
            lower_region_to_cert_dag(before_module, breg),
            lower_region_to_cert_dag(after_module, areg),
        ) else {
            return Err(bind_err("function body cannot lower to pure CertNode DAG"));
        };
        let _ = TAG_APPLY_BASE
            .checked_add(fid.0)
            .map(|tag| op_sigs.insert(tag, (b_dag.param_sorts.clone(), b_dag.result_sort)));
        lowered.push((fid, b_dag, a_dag));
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
        || before_module.cryptosafe_funcs != after_module.cryptosafe_funcs
        || before_module.memoized_funcs != after_module.memoized_funcs
        || before_module.intrinsics != after_module.intrinsics
        || before_module.cpu_tiers != after_module.cpu_tiers
        || before_module.tier_variants != after_module.tier_variants
        || before_module.foreign_imports != after_module.foreign_imports
        || before_module.c_exports != after_module.c_exports
    {
        return Err(bind_err("modules differ in functions, entry, or metadata"));
    }
    let Some(cert_flat) = compute_all_flat_ac_digests(&cert.terms) else {
        return Err(bind_err("malformed cert term arena"));
    };
    let init_d = (
        egraph.initial_term_digest,
        cert_flat[cert.initial_root.0 as usize],
    );
    let fin_d = (
        egraph.final_term_digest,
        cert_flat[cert.final_root.0 as usize],
    );
    let (lowered, op_sigs) = lower_module_pair(before_module, after_module)?;
    let cs_set: FastHashSet<FuncId> = before_module.cryptosafe_funcs.iter().copied().collect();
    let mut bound_cache: FastHashMap<_, Option<EGraphVerifyReport>> = FastHashMap::default();
    let mut matched_report: Option<EGraphVerifyReport> = None;

    for (fid, b_dag, a_dag) in &lowered {
        let same = b_dag.typed_digest() == a_dag.typed_digest();
        let Some(root_sort) = check_apply_frame_match(b_dag, a_dag, init_d, fin_d) else {
            if same {
                continue;
            }
            return Err(bind_err("rewritten function mismatches cert endpoints"));
        };
        let is_cs = cs_set.contains(fid);
        let cache_key = (b_dag.param_sorts.as_slice(), root_sort, is_cs);
        if let Some(cached) = bound_cache.get(&cache_key) {
            if let Some(rep) = cached {
                matched_report = Some(*rep);
                continue;
            } else if same {
                continue;
            }
        }
        let bound_res = if check_var_sorts_against_params(cert, &b_dag.param_sorts) {
            reverify_cert_bound(cert, policy, &b_dag.param_sorts, &op_sigs, root_sort, is_cs)
        } else {
            Err(bind_err("cert var_sorts disagrees with function params"))
        };
        match bound_res {
            Ok(rep) => {
                bound_cache.insert(cache_key, Some(rep));
                matched_report = Some(rep);
            }
            Err(_) if same => {
                bound_cache.insert(cache_key, None);
            }
            Err(err) => return Err(err),
        }
    }
    for (_, b_dag, a_dag) in &lowered {
        validate_direct_apply_sorts(&b_dag.raw_terms, &b_dag.raw_sorts, TAG_APPLY_BASE, &op_sigs)?;
        validate_direct_apply_sorts(&a_dag.raw_terms, &a_dag.raw_sorts, TAG_APPLY_BASE, &op_sigs)?;
        check_after_refined_facts(
            &b_dag.typed_digests,
            &b_dag.refined_nodes,
            &a_dag.typed_digests,
            &a_dag.refined_nodes,
        )?;
    }

    matched_report.ok_or_else(|| bind_err("no function binds cert endpoints"))
}
