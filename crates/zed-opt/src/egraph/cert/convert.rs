//! Term-arena hashconsing, operator/pattern conversion, `@cryptosafe` secret
//! table extraction, and `TraceOrderCert` preservation witness construction
//! (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertLawFlags, CertNode, CertPat, CertPatNode, CertRewriteSafety,
    CertRuleGuard, CertTermId, CertUnaryOp, TraceOrderPreservationWitness, VerifiedCustomRule,
    VersionPreservationEntry,
};
use zed_verify::trace_order::{TraceOrderCert, verify_trace_order_cert};
use zed_zir::{ValueId, VersionRank, ZirModule};

use super::super::analysis::RewriteSafety;
use super::super::core::EGraph;
use super::super::node::{EAcOp, EBinOp, ENode, ENodeId, EUnaryOp};
use super::super::pat::{EPat, EPatNode};
use super::super::rules::{EGraphRewriteRule, ProofLawFlag, ProofLawSet, RuleGuard};
use super::CertEmitError;

/// Hashconsed post-ordered builder for `EGraphCert::terms`.
pub(crate) struct CertTermBuilder {
    terms: Vec<CertNode>,
    intern: FastHashMap<CertNode, CertTermId>,
    max_terms: usize,
}

impl CertTermBuilder {
    pub(crate) fn new(max_terms: usize) -> Self {
        Self {
            terms: Vec::new(),
            intern: FastHashMap::default(),
            max_terms,
        }
    }

    pub(crate) fn intern(&mut self, node: CertNode) -> Result<CertTermId, CertEmitError> {
        if let Some(&tid) = self.intern.get(&node) {
            return Ok(tid);
        }
        if self.terms.len() >= self.max_terms {
            return Err(CertEmitError::LimitExceeded {
                field: "terms",
                count: self.terms.len().saturating_add(1),
                limit: self.max_terms,
            });
        }
        let id = CertTermId(u32::try_from(self.terms.len()).unwrap_or(u32::MAX));
        self.terms.push(node.clone());
        self.intern.insert(node, id);
        Ok(id)
    }

    pub(crate) fn terms(&self) -> &[CertNode] {
        &self.terms
    }

    pub(crate) fn into_terms(self) -> Vec<CertNode> {
        self.terms
    }
}

/// Strictly iterative post-order materialization of immutable raw e-node `root`
/// into `builder`, memoized in `node_term_cache` (`classes[c].rep_node < nid`).
pub(crate) fn materialize_raw_node(
    eg: &EGraph,
    builder: &mut CertTermBuilder,
    node_term_cache: &mut [Option<CertTermId>],
    root: ENodeId,
) -> Result<CertTermId, CertEmitError> {
    if let Some(tid) = node_term_cache[root.0 as usize] {
        return Ok(tid);
    }
    let classes = eg.classes_ref();
    let mut stack: Vec<(ENodeId, bool)> = vec![(root, false)];
    while let Some((nid, ready)) = stack.pop() {
        let ni = nid.0 as usize;
        if node_term_cache[ni].is_some() {
            continue;
        }
        let raw = eg.raw_node(nid)?;
        if !ready {
            stack.push((nid, true));
            let mut missing = Vec::new();
            raw.for_each_child(|c| {
                let rep = classes[c.0 as usize].rep_node;
                if node_term_cache[rep.0 as usize].is_none() {
                    missing.push(rep);
                }
            });
            for child_rep in missing.into_iter().rev() {
                stack.push((child_rep, false));
            }
            continue;
        }
        let cert_node = raw_enode_to_cert(raw, |c| {
            let rep = classes[c.0 as usize].rep_node;
            node_term_cache[rep.0 as usize].unwrap_or(CertTermId(0))
        });
        let tid = builder.intern(cert_node)?;
        node_term_cache[ni] = Some(tid);
    }
    Ok(node_term_cache[root.0 as usize].unwrap_or(CertTermId(0)))
}

pub(crate) fn raw_enode_to_cert(
    raw: &ENode,
    mut child_tid: impl FnMut(super::super::node::EClassId) -> CertTermId,
) -> CertNode {
    match raw {
        ENode::ConstInt(v) => CertNode::ConstInt(v.clone()),
        ENode::ConstRat(r) => CertNode::ConstRat(r.clone()),
        ENode::ConstF64(f) => CertNode::ConstF64(*f),
        ENode::ConstF32(f) => CertNode::ConstF32(*f),
        ENode::ConstBool(b) => CertNode::ConstBool(*b),
        ENode::Var(v) => CertNode::Var(*v),
        ENode::Unary(op, a) => CertNode::Unary(unary_to_cert(*op), child_tid(*a)),
        ENode::Binary(op, a, b) => CertNode::Binary(bin_to_cert(*op), child_tid(*a), child_tid(*b)),
        ENode::AcMulti(op, args) => {
            let tids = args.iter().map(|&c| child_tid(c)).collect();
            CertNode::AcMulti(ac_to_cert(*op), tids)
        }
        ENode::CtSelect {
            cond,
            then_val,
            else_val,
        } => CertNode::CtSelect {
            cond: child_tid(*cond),
            then_val: child_tid(*then_val),
            else_val: child_tid(*else_val),
        },
        ENode::Op { tag, args } => {
            let tids = args.iter().map(|&c| child_tid(c)).collect();
            CertNode::Op {
                tag: *tag,
                args: tids,
            }
        }
    }
}

/// Maps `EUnaryOp` to [`CertUnaryOp`].
#[must_use]
pub const fn unary_to_cert(op: EUnaryOp) -> CertUnaryOp {
    match op {
        EUnaryOp::Neg => CertUnaryOp::Neg,
        EUnaryOp::Not => CertUnaryOp::Not,
        EUnaryOp::BitNot => CertUnaryOp::BitNot,
        EUnaryOp::Abs => CertUnaryOp::Abs,
        EUnaryOp::Exp => CertUnaryOp::Exp,
        EUnaryOp::Log => CertUnaryOp::Log,
        EUnaryOp::Sin => CertUnaryOp::Sin,
        EUnaryOp::Cos => CertUnaryOp::Cos,
        EUnaryOp::Wipe => CertUnaryOp::Wipe,
    }
}

/// Maps `EBinOp` to [`CertBinOp`].
#[must_use]
pub const fn bin_to_cert(op: EBinOp) -> CertBinOp {
    match op {
        EBinOp::Sub => CertBinOp::Sub,
        EBinOp::Div => CertBinOp::Div,
        EBinOp::Mod => CertBinOp::Mod,
        EBinOp::Pow => CertBinOp::Pow,
        EBinOp::Shl => CertBinOp::Shl,
        EBinOp::Shr => CertBinOp::Shr,
        EBinOp::Eq => CertBinOp::Eq,
        EBinOp::Ne => CertBinOp::Ne,
        EBinOp::Lt => CertBinOp::Lt,
        EBinOp::Le => CertBinOp::Le,
        EBinOp::Gt => CertBinOp::Gt,
        EBinOp::Ge => CertBinOp::Ge,
    }
}

/// Maps `EAcOp` to [`CertAcOp`].
#[must_use]
pub const fn ac_to_cert(op: EAcOp) -> CertAcOp {
    match op {
        EAcOp::Add => CertAcOp::Add,
        EAcOp::Mul => CertAcOp::Mul,
        EAcOp::BitAnd => CertAcOp::BitAnd,
        EAcOp::BitOr => CertAcOp::BitOr,
        EAcOp::BitXor => CertAcOp::BitXor,
        EAcOp::Min => CertAcOp::Min,
        EAcOp::Max => CertAcOp::Max,
        EAcOp::And => CertAcOp::And,
        EAcOp::Or => CertAcOp::Or,
        EAcOp::SetUnion => CertAcOp::SetUnion,
        EAcOp::SetInter => CertAcOp::SetInter,
    }
}

/// Maps `RewriteSafety` to [`CertRewriteSafety`].
#[must_use]
pub const fn safety_to_cert(s: RewriteSafety) -> CertRewriteSafety {
    match s {
        RewriteSafety::SecretSafe => CertRewriteSafety::SecretSafe,
        RewriteSafety::PublicOnly => CertRewriteSafety::PublicOnly,
        RewriteSafety::EliminatesWipe => CertRewriteSafety::EliminatesWipe,
    }
}

/// Maps [`ProofLawSet`] to [`CertLawFlags`].
#[must_use]
pub const fn flags_to_cert(laws: ProofLawSet) -> CertLawFlags {
    let mut bits = 0u8;
    if laws.contains(ProofLawFlag::ExactInteger) {
        bits |= CertLawFlags::EXACT_INTEGER_BIT;
    }
    if laws.contains(ProofLawFlag::ExactBooleanBitwise) {
        bits |= CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT;
    }
    if laws.contains(ProofLawFlag::ApproxOrReals) {
        bits |= CertLawFlags::APPROX_OR_REALS_BIT;
    }
    if laws.contains(ProofLawFlag::Distributive) {
        bits |= CertLawFlags::DISTRIBUTIVE_BIT;
    }
    CertLawFlags::EMPTY.with_bits(bits)
}

/// Converts a custom [`EGraphRewriteRule`] into [`VerifiedCustomRule`] for `VerifyPolicy`.
#[must_use]
pub fn rule_to_verified_custom(rule: &EGraphRewriteRule) -> VerifiedCustomRule {
    let guard = match rule.guard {
        RuleGuard::Always => CertRuleGuard::Always,
        RuleGuard::NonFloatClass => CertRuleGuard::NonFloatClass,
        RuleGuard::FloatClassOnly => CertRuleGuard::FloatClassOnly,
        RuleGuard::NoWipeInMatched => CertRuleGuard::NoWipeInMatched,
    };
    let required_flag_bit = rule.requires_proof_flag.map(|f| match f {
        ProofLawFlag::ExactInteger => CertLawFlags::EXACT_INTEGER_BIT,
        ProofLawFlag::ExactBooleanBitwise => CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT,
        ProofLawFlag::ApproxOrReals => CertLawFlags::APPROX_OR_REALS_BIT,
        ProofLawFlag::Distributive => CertLawFlags::DISTRIBUTIVE_BIT,
    });
    VerifiedCustomRule {
        rule_id: rule.id,
        lhs: epat_to_cert_pat(&rule.lhs),
        rhs: epat_to_cert_pat(&rule.rhs),
        safety: safety_to_cert(rule.safety),
        guard,
        required_flag_bit,
    }
}

/// Converts an acyclic [`EPat`] into a post-ordered [`CertPat`] strictly iteratively.
#[must_use]
pub fn epat_to_cert_pat(pat: &EPat) -> CertPat {
    let n = pat.nodes().len();
    let mut remap = vec![u32::MAX; n];
    let mut out = Vec::with_capacity(n);
    let mut stack = vec![(pat.root().0 as usize, false)];
    while let Some((idx, ready)) = stack.pop() {
        if remap[idx] != u32::MAX {
            continue;
        }
        let node = &pat.nodes()[idx];
        if !ready {
            stack.push((idx, true));
            let mut children = Vec::new();
            node.for_each_child(|c| children.push(c.0 as usize));
            for c in children.into_iter().rev() {
                if remap[c] == u32::MAX {
                    stack.push((c, false));
                }
            }
            continue;
        }
        let converted = convert_pat_node(node, &remap);
        remap[idx] = u32::try_from(out.len()).unwrap_or(u32::MAX);
        out.push(converted);
    }
    let root = remap[pat.root().0 as usize];
    CertPat { nodes: out, root }
}

fn convert_pat_node(node: &EPatNode, remap: &[u32]) -> CertPatNode {
    match node {
        EPatNode::Var(v) => CertPatNode::Var(v.0),
        EPatNode::ConstInt(v) => CertPatNode::ConstInt(v.clone()),
        EPatNode::ConstRat(r) => CertPatNode::ConstRat(r.clone()),
        EPatNode::ConstF64(f) => CertPatNode::ConstF64(*f),
        EPatNode::ConstF32(f) => CertPatNode::ConstF32(*f),
        EPatNode::ConstBool(b) => CertPatNode::ConstBool(*b),
        EPatNode::Unary(op, a) => CertPatNode::Unary(unary_to_cert(*op), remap[a.0 as usize]),
        EPatNode::Binary(op, a, b) => {
            CertPatNode::Binary(bin_to_cert(*op), remap[a.0 as usize], remap[b.0 as usize])
        }
        EPatNode::AcMulti(op, args) => CertPatNode::AcMulti(
            ac_to_cert(*op),
            args.iter().map(|c| remap[c.0 as usize]).collect(),
        ),
        EPatNode::CtSelect {
            cond,
            then_val,
            else_val,
        } => CertPatNode::CtSelect {
            cond: remap[cond.0 as usize],
            then_val: remap[then_val.0 as usize],
            else_val: remap[else_val.0 as usize],
        },
        EPatNode::Op { tag, args } => CertPatNode::Op {
            tag: *tag,
            args: args.iter().map(|c| remap[c.0 as usize]).collect(),
        },
    }
}

/// Extracts canonical strictly ascending `(secret_vars, secret_roots)` for `terms`.
///
/// Marks every materialized `Var(v)` belonging to a secret e-class in `secret_vars`,
/// and adds explicit non-`Var` `secret_roots` only when a secret e-class does not
/// already derive its secrecy from any `secret_vars` descendant.
pub(crate) fn extract_secret_annotations(
    eg: &EGraph,
    node_term_cache: &[Option<CertTermId>],
    terms: &[CertNode],
    extra_secret_vars: &[u32],
) -> (Vec<u32>, Vec<CertTermId>) {
    let uf = eg.uf_ref();
    let classes = eg.classes_ref();
    let mut secret_vars: Vec<u32> = extra_secret_vars.to_vec();
    for (ni, &maybe_tid) in node_term_cache.iter().enumerate() {
        let Some(_) = maybe_tid else {
            continue;
        };
        let nid = ENodeId(u32::try_from(ni).unwrap_or(u32::MAX));
        if let Ok(ENode::Var(v)) = eg.raw_node(nid) {
            let root = uf.find_immutable(eg.node_class[ni].0) as usize;
            if classes[root].secret {
                secret_vars.push(*v);
            }
        }
    }
    secret_vars.sort_unstable();
    secret_vars.dedup();

    let sv_set: FastHashSet<u32> = secret_vars.iter().copied().collect();
    let mut derived = vec![false; terms.len()];
    for (idx, node) in terms.iter().enumerate() {
        let mut s = matches!(node, CertNode::Var(v) if sv_set.contains(v));
        node.for_each_child(|c| {
            s |= derived[c.0 as usize];
        });
        derived[idx] = s;
    }

    let mut raw_has_secret_var = vec![false; eg.raw_nodes.len()];
    let mut class_has_secret_var = vec![false; classes.len()];
    for (ni, raw) in eg.raw_nodes.iter().enumerate() {
        let root = uf.find_immutable(eg.node_class[ni].0) as usize;
        let mut has_sv = matches!(raw, ENode::Var(_)) && classes[root].secret;
        raw.for_each_child(|c| {
            let rep = classes[c.0 as usize].rep_node.0 as usize;
            has_sv |= raw_has_secret_var[rep];
        });
        raw_has_secret_var[ni] = has_sv;
        if has_sv {
            class_has_secret_var[root] = true;
        }
    }

    let mut secret_roots: Vec<CertTermId> = Vec::new();
    for (ni, &maybe_tid) in node_term_cache.iter().enumerate() {
        let Some(tid) = maybe_tid else {
            continue;
        };
        if derived[tid.0 as usize] {
            continue;
        }
        let root = uf.find_immutable(eg.node_class[ni].0) as usize;
        if classes[root].secret && !class_has_secret_var[root] {
            secret_roots.push(tid);
        }
    }
    secret_roots.sort_unstable();
    secret_roots.dedup();
    (secret_vars, secret_roots)
}

/// Builds and pre-validates a canonical [`TraceOrderPreservationWitness`] binding
/// pre- and post-rewrite ZIR modules, verified `TraceOrderCert`s, and exact
/// `VersionRank` preservation across `value_provenance`.
pub fn build_trace_preservation_witness(
    before_module: &ZirModule,
    before_trace: &TraceOrderCert,
    after_module: &ZirModule,
    after_trace: &TraceOrderCert,
    value_provenance: &[(ValueId, ValueId)],
    interner: &Interner,
) -> Result<TraceOrderPreservationWitness, CertEmitError> {
    let before_rep =
        verify_trace_order_cert(before_module, before_trace, interner).map_err(|source| {
            CertEmitError::TraceOrderFailed {
                side: "before",
                source,
            }
        })?;
    let after_rep =
        verify_trace_order_cert(after_module, after_trace, interner).map_err(|source| {
            CertEmitError::TraceOrderFailed {
                side: "after",
                source,
            }
        })?;

    let before_ranks: FastHashMap<ValueId, VersionRank> = before_module
        .ddg_ranks
        .iter()
        .map(|e| (e.value, e.version_rank))
        .collect();
    let after_ranks: FastHashMap<ValueId, VersionRank> = after_module
        .ddg_ranks
        .iter()
        .map(|e| (e.value, e.version_rank))
        .collect();

    let mut preserved: Vec<VersionPreservationEntry> = Vec::with_capacity(value_provenance.len());
    for &(after_value, before_value) in value_provenance {
        let Some(&b_rank) = before_ranks.get(&before_value) else {
            return Err(CertEmitError::InvalidVersionProvenance { value: after_value });
        };
        let Some(&a_rank) = after_ranks.get(&after_value) else {
            return Err(CertEmitError::InvalidVersionProvenance { value: after_value });
        };
        if b_rank != a_rank {
            return Err(CertEmitError::InvalidVersionProvenance { value: after_value });
        }
        preserved.push(VersionPreservationEntry {
            after_value,
            before_value,
            expected_rank: a_rank,
        });
    }
    preserved.sort_unstable_by_key(|e| e.after_value);
    if preserved
        .windows(2)
        .any(|w| w[0].after_value == w[1].after_value)
    {
        return Err(CertEmitError::InvalidVersionProvenance {
            value: preserved[0].after_value,
        });
    }
    let covered: FastHashSet<ValueId> = preserved.iter().map(|e| e.after_value).collect();
    for entry in &after_module.ddg_ranks {
        if !covered.contains(&entry.value) {
            return Err(CertEmitError::InvalidVersionProvenance { value: entry.value });
        }
    }

    Ok(TraceOrderPreservationWitness {
        before_module_alpha_hash: before_rep.module_alpha_hash,
        before_trace_cert_digest: before_rep.cert_digest,
        after_module_alpha_hash: after_rep.module_alpha_hash,
        after_trace_cert_digest: after_rep.cert_digest,
        preserved_versions: preserved,
    })
}
