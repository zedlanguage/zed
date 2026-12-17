//! Independent tiny-TCB certificate verifier for Producer-Consumer
//! State-Machine Product Co-Specialization (Law M4, `zed-opt::sm_fuse`).
//!
//! Strictly Layer 0/1 isolated: depends ONLY on `zed-ds`, `zed-hash`,
//! `zed-intern`, `zed-zir`, and `thiserror` — never on `zed-opt`, `zed-check`,
//! `zed-stage`, or `zed-codegen`.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{
    FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirError, ZirModule, alpha_hash_module,
    validate_module,
};

use crate::Grade;

#[path = "sm_fuse_check_ir.rs"]
mod sm_fuse_check_ir;
use sm_fuse_check_ir::{count_module_collection_ops, verify_non_escape_in_func};

#[cfg(test)]
#[path = "sm_fuse_check_tests.rs"]
mod tests;

/// Domain-separation version tag for [`SmFuseCert`] BLAKE3 commitments.
pub const SM_FUSE_CERT_HASH_TAG: &str = "zed.opt.sm_fuse_cert.v1";

/// Self-contained certificate binding a producer-consumer state-machine fusion
/// step `(pre_module -> post_module)` to independently checkable invariants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SmFuseCert {
    /// α-invariant BLAKE3 digest of the pre-fusion [`ZirModule`].
    pub pre_module_digest: Digest,
    /// α-invariant BLAKE3 digest of the post-fusion [`ZirModule`].
    pub post_module_digest: Digest,
    /// Producer `Theta` or loop-guard `Gamma` node in `pre_module`.
    pub producer_loop_node: NodeId,
    /// Consumer `Theta` or loop-guard `Gamma` node in `pre_module`.
    pub consumer_loop_node: NodeId,
    /// Number of loop-carried state slots extracted from the producer.
    pub producer_state_arity: u32,
    /// Number of loop-carried state slots extracted from the consumer.
    pub consumer_state_arity: u32,
    /// `true` iff consumer early exit short-circuits the fused producer loop.
    pub early_exit_short_circuit: bool,
    /// `true` iff the producer loop was proved pure and failure-free (total).
    pub producer_proved_total: bool,
    /// Framed `Domain::Zir` BLAKE3 commitment over all certificate fields.
    pub cert_digest: Digest,
}

impl SmFuseCert {
    fn to_spec(&self) -> SmFuseCertSpec {
        SmFuseCertSpec {
            pre_module_digest: self.pre_module_digest,
            post_module_digest: self.post_module_digest,
            producer_loop_node: self.producer_loop_node,
            consumer_loop_node: self.consumer_loop_node,
            producer_state_arity: self.producer_state_arity,
            consumer_state_arity: self.consumer_state_arity,
            early_exit_short_circuit: self.early_exit_short_circuit,
            producer_proved_total: self.producer_proved_total,
        }
    }
}

/// Verified audit report returned by [`verify_sm_fuse_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SmFuseAuditReport {
    /// Independently established verification grade (`Grade::Proved`).
    pub grade: Grade,
    /// Verified producer loop node in `pre_module`.
    pub producer_loop_node: NodeId,
    /// Verified consumer loop node in `pre_module`.
    pub consumer_loop_node: NodeId,
    /// Whether early-exit short-circuiting was verified sound.
    pub early_exit_short_circuit: bool,
    /// Whether producer totality was independently verified.
    pub producer_proved_total: bool,
    /// Count of intermediate collection ops in `pre_module`.
    pub pre_collection_ops: usize,
    /// Count of intermediate collection ops in `post_module`.
    pub post_collection_ops: usize,
}

/// Fail-closed error taxonomy for [`verify_sm_fuse_cert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SmFuseCertError {
    /// Pre-fusion ZIR failed validation.
    #[error("invalid pre-fusion ZIR module: {0}")]
    InvalidPreModule(ZirError),
    /// Post-fusion ZIR failed validation.
    #[error("invalid post-fusion ZIR module: {0}")]
    InvalidPostModule(ZirError),
    /// Certificate digest mismatch.
    #[error("state-machine fusion certificate digest mismatch")]
    CertDigestMismatch,
    /// Pre-fusion digest mismatch.
    #[error("pre-fusion module digest mismatch")]
    PreDigestMismatch,
    /// Post-fusion digest mismatch.
    #[error("post-fusion module digest mismatch")]
    PostDigestMismatch,
    /// Missing or invalid producer loop node.
    #[error("invalid producer loop node {0:?}")]
    InvalidProducerNode(NodeId),
    /// Missing or invalid consumer loop node.
    #[error("invalid consumer loop node {0:?}")]
    InvalidConsumerNode(NodeId),
    /// Forbidden isolation boundary crossed.
    #[error("forbidden isolation boundary violated: {0}")]
    ForbiddenIsolationBoundary(&'static str),
    /// Intermediate collection escapes consumer.
    #[error("intermediate collection value {0:?} escapes consumer")]
    EscapingIntermediateCollection(ValueId),
    /// Early-exit short-circuit on non-total producer.
    #[error("unsound early-exit short-circuit: {0}")]
    UnsoundEarlyExitShortCircuit(&'static str),
    /// Post-fusion module did not eliminate collection ops.
    #[error("intermediate collection not eliminated (pre={pre_ops}, post={post_ops})")]
    IntermediateNotEliminated {
        /// Pre-fusion collection op count.
        pre_ops: usize,
        /// Post-fusion collection op count.
        post_ops: usize,
    },
}

/// Input parameters for computing or constructing an [`SmFuseCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SmFuseCertSpec {
    /// α-invariant BLAKE3 digest of `pre_module`.
    pub pre_module_digest: Digest,
    /// α-invariant BLAKE3 digest of `post_module`.
    pub post_module_digest: Digest,
    /// Producer `Theta` or loop-guard `Gamma` node in `pre_module`.
    pub producer_loop_node: NodeId,
    /// Consumer `Theta` or loop-guard `Gamma` node in `pre_module`.
    pub consumer_loop_node: NodeId,
    /// Producer loop-carried state arity.
    pub producer_state_arity: u32,
    /// Consumer loop-carried state arity.
    pub consumer_state_arity: u32,
    /// Whether early-exit short-circuiting was enabled.
    pub early_exit_short_circuit: bool,
    /// Whether the producer was proved total and failure-free.
    pub producer_proved_total: bool,
}

/// Computes the framed `Domain::Zir` BLAKE3 commitment for an [`SmFuseCert`].
#[must_use]
pub fn compute_sm_fuse_cert_digest(spec: &SmFuseCertSpec) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(SM_FUSE_CERT_HASH_TAG);
    h.write_bytes(spec.pre_module_digest.as_bytes());
    h.write_bytes(spec.post_module_digest.as_bytes());
    h.write_u32(spec.producer_loop_node.to_u32());
    h.write_u32(spec.consumer_loop_node.to_u32());
    h.write_u32(spec.producer_state_arity);
    h.write_u32(spec.consumer_state_arity);
    h.write_u8(u8::from(spec.early_exit_short_circuit));
    h.write_u8(u8::from(spec.producer_proved_total));
    h.finish()
}

/// Builds a cryptographically committed [`SmFuseCert`] from [`SmFuseCertSpec`].
#[must_use]
pub fn build_sm_fuse_cert(spec: SmFuseCertSpec) -> SmFuseCert {
    let cert_digest = compute_sm_fuse_cert_digest(&spec);
    SmFuseCert {
        pre_module_digest: spec.pre_module_digest,
        post_module_digest: spec.post_module_digest,
        producer_loop_node: spec.producer_loop_node,
        consumer_loop_node: spec.consumer_loop_node,
        producer_state_arity: spec.producer_state_arity,
        consumer_state_arity: spec.consumer_state_arity,
        early_exit_short_circuit: spec.early_exit_short_circuit,
        producer_proved_total: spec.producer_proved_total,
        cert_digest,
    }
}

/// Independently verifies an [`SmFuseCert`] against `(pre_module, post_module)`.
///
/// # Errors
/// Fails closed with [`SmFuseCertError`] on any digest mismatch, invalid ZIR,
/// isolation violation, escaping collection, unsound early-exit, or zero reduction.
pub fn verify_sm_fuse_cert(
    pre_module: &ZirModule,
    post_module: &ZirModule,
    cert: &SmFuseCert,
    interner: &Interner,
) -> Result<SmFuseAuditReport, SmFuseCertError> {
    let spec = cert.to_spec();
    if compute_sm_fuse_cert_digest(&spec) != cert.cert_digest {
        return Err(SmFuseCertError::CertDigestMismatch);
    }
    validate_module(pre_module).map_err(SmFuseCertError::InvalidPreModule)?;
    validate_module(post_module).map_err(SmFuseCertError::InvalidPostModule)?;
    if alpha_hash_module(pre_module, interner).ok() != Some(cert.pre_module_digest) {
        return Err(SmFuseCertError::PreDigestMismatch);
    }
    if alpha_hash_module(post_module, interner).ok() != Some(cert.post_module_digest) {
        return Err(SmFuseCertError::PostDigestMismatch);
    }
    if cert.producer_loop_node == cert.consumer_loop_node {
        return Err(SmFuseCertError::InvalidConsumerNode(
            cert.consumer_loop_node,
        ));
    }
    let prod_fn = verify_loop_node_and_owner(pre_module, cert.producer_loop_node, true)?;
    let cons_fn = verify_loop_node_and_owner(pre_module, cert.consumer_loop_node, false)?;
    check_isolation(pre_module, prod_fn, cert.producer_loop_node)?;
    check_isolation(pre_module, cons_fn, cert.consumer_loop_node)?;
    if prod_fn == cons_fn {
        verify_non_escape_in_func(
            pre_module,
            prod_fn,
            cert.producer_loop_node,
            cert.consumer_loop_node,
        )?;
    }
    if cert.early_exit_short_circuit {
        if !cert.producer_proved_total {
            return Err(SmFuseCertError::UnsoundEarlyExitShortCircuit(
                "early_exit_short_circuit requires producer_proved_total",
            ));
        }
        verify_producer_strictly_total(pre_module, cert.producer_loop_node)?;
    }
    let pre_ops = count_module_collection_ops(pre_module);
    let post_ops = count_module_collection_ops(post_module);
    if post_ops >= pre_ops {
        return Err(SmFuseCertError::IntermediateNotEliminated { pre_ops, post_ops });
    }
    Ok(SmFuseAuditReport {
        grade: Grade::Proved,
        producer_loop_node: cert.producer_loop_node,
        consumer_loop_node: cert.consumer_loop_node,
        early_exit_short_circuit: cert.early_exit_short_circuit,
        producer_proved_total: cert.producer_proved_total,
        pre_collection_ops: pre_ops,
        post_collection_ops: post_ops,
    })
}

fn push_node_child_regions(module: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            let _ = module
                .gamma_branches(branches)
                .map(|brs| stack.extend_from_slice(brs));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            let _ = module
                .else_arms(arms)
                .map(|s| stack.extend(s.iter().map(|arm| arm.handler)));
            if let Some(def) = default_arm {
                stack.push(def);
            }
        }
        _ => {}
    }
}

fn collect_node_subtree_regions(module: &ZirModule, nid: NodeId) -> Vec<RegionId> {
    let mut stack = Vec::new();
    let _ = module
        .nodes
        .get(nid)
        .map(|node| push_node_child_regions(module, node.kind, &mut stack));
    let mut out = Vec::new();
    while let Some(rid) = stack.pop() {
        out.push(rid);
        let _ = module.regions.get(rid).map(|reg| {
            for n in reg.nodes.iter().filter_map(|&c| module.nodes.get(c)) {
                push_node_child_regions(module, n.kind, &mut stack);
            }
        });
    }
    out
}

fn verify_loop_node_and_owner(
    module: &ZirModule,
    nid: NodeId,
    is_producer: bool,
) -> Result<FuncId, SmFuseCertError> {
    let invalid = || {
        if is_producer {
            SmFuseCertError::InvalidProducerNode(nid)
        } else {
            SmFuseCertError::InvalidConsumerNode(nid)
        }
    };
    let node = module.nodes.get(nid).ok_or_else(invalid)?;
    let has_theta = match node.kind {
        NodeKind::Theta { .. } => true,
        NodeKind::Gamma { .. } => collect_node_subtree_regions(module, nid)
            .into_iter()
            .any(|r| {
                module.regions.get(r).is_some_and(|reg| {
                    reg.nodes.iter().any(|&n| {
                        matches!(
                            module.nodes.get(n).map(|x| x.kind),
                            Some(NodeKind::Theta { .. })
                        )
                    })
                })
            }),
        _ => false,
    };
    if !has_theta {
        return Err(invalid());
    }
    find_owning_func(module, node.region).ok_or_else(invalid)
}

fn find_owning_func(module: &ZirModule, target_region: RegionId) -> Option<FuncId> {
    for (fid, func) in module.funcs.iter_enumerated() {
        let mut stack = vec![func.body];
        while let Some(rid) = stack.pop() {
            if rid == target_region {
                return Some(fid);
            }
            let _ = module.regions.get(rid).map(|reg| {
                for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                    push_node_child_regions(module, n.kind, &mut stack);
                }
            });
        }
    }
    None
}

fn check_isolation(
    module: &ZirModule,
    fid: FuncId,
    loop_nid: NodeId,
) -> Result<(), SmFuseCertError> {
    if module.is_cryptosafe_func(fid) {
        return Err(SmFuseCertError::ForbiddenIsolationBoundary("@cryptosafe"));
    }
    if module.is_memoized_func(fid) {
        return Err(SmFuseCertError::ForbiddenIsolationBoundary("@memoized"));
    }
    for rid in collect_node_subtree_regions(module, loop_nid) {
        for reg in module.regions.get(rid).into_iter() {
            for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                match n.kind {
                    NodeKind::PortCall { .. } => {
                        return Err(SmFuseCertError::ForbiddenIsolationBoundary("PortCall"));
                    }
                    NodeKind::ParFork { .. }
                    | NodeKind::ParBool { .. }
                    | NodeKind::DagSchedule { .. } => {
                        return Err(SmFuseCertError::ForbiddenIsolationBoundary("ParFork"));
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

fn verify_producer_strictly_total(
    module: &ZirModule,
    prod_nid: NodeId,
) -> Result<(), SmFuseCertError> {
    for rid in collect_node_subtree_regions(module, prod_nid) {
        for reg in module.regions.get(rid).into_iter() {
            for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                let reason = match n.kind {
                    NodeKind::ElseHandle { .. } => Some("producer contains ElseHandle"),
                    NodeKind::Prim(PrimOp::AtomWrap(_)) => Some("producer contains AtomWrap"),
                    NodeKind::Prim(PrimOp::Div | PrimOp::Mod) => {
                        Some("producer contains fallible division/modulo")
                    }
                    NodeKind::Apply { .. } => Some("producer contains unverified call"),
                    _ => None,
                };
                if let Some(msg) = reason {
                    return Err(SmFuseCertError::UnsoundEarlyExitShortCircuit(msg));
                }
            }
        }
    }
    Ok(())
}
