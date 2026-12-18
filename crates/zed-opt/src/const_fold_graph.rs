//! Pure 64-bit integer constant folding and rewrite certificate primitives
//! over the flat [`ZirGraph`] representation.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::ContentAddress;
use zed_zir::{NodeId, ZirGraph, ZirNode, ZirOp, ZirRegion};

use crate::FoldPlanError;

/// Named algebraic rewrite rule recorded in certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RewriteRule {
    /// Constant integer folding (`ConstI64 op ConstI64 -> ConstI64`).
    ConstFoldI64,
}

/// One atomic verified rewrite step connecting two ZIR content addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RewriteStep {
    /// Rule applied in this step.
    pub rule: RewriteRule,
    /// Graph content address prior to the step.
    pub before: ContentAddress,
    /// Graph content address after the step.
    pub after: ContentAddress,
}

/// Chain of rewrite steps emitted by an optimization pipeline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteCertificate {
    /// Initial unoptimized graph content address.
    pub initial: ContentAddress,
    /// Final optimized graph content address.
    pub final_addr: ContentAddress,
    /// Ordered rewrite steps linking `initial` to `final_addr`.
    pub steps: Vec<RewriteStep>,
}

/// Errors returned by optimization passes.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum OptError {
    /// Input ZIR graph failed structural validation.
    #[error("cannot optimize invalid ZIR: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Emitted rewrite certificate failed structural validation.
    #[error("invalid rewrite certificate: {0}")]
    InvalidCert(#[from] zed_verify::CertError),
    /// A `ParFold` or reduction plan violated algebraic or determinism rules.
    #[error("invalid fold plan: {0}")]
    InvalidFoldPlan(#[from] FoldPlanError),
    /// A compiler-pushdown ML kernel plan violated a structural or unit invariant.
    #[error("invalid ML kernel plan: {0}")]
    MlKernel(#[from] zed_zir::ml_kernel::MlKernelError),
}

/// Folds pure 64-bit integer constant arithmetic nodes (when no overflow occurs)
/// and emits a [`RewriteCertificate`].
pub fn fold_constants(graph: &ZirGraph) -> Result<(ZirGraph, RewriteCertificate), OptError> {
    graph.validate()?;
    let before = graph.content_address();
    let mut regions = Vec::with_capacity(graph.regions.len());
    let mut changed = false;

    for root in &graph.regions {
        let mut consts: Vec<Option<i64>> = Vec::with_capacity(root.nodes.len());
        let mut new_nodes: Vec<ZirNode> = Vec::with_capacity(root.nodes.len());
        for node in &root.nodes {
            let folded = eval_const_i64_node(node, &consts);
            consts.push(folded);
            if let Some(val) = folded
                && !matches!(node.op, ZirOp::ConstI64(_))
            {
                changed = true;
                new_nodes.push(ZirNode {
                    op: ZirOp::ConstI64(val),
                    inputs: Vec::new(),
                });
            } else {
                new_nodes.push(node.clone());
            }
        }
        regions.push(ZirRegion {
            nodes: new_nodes,
            result: root.result.map(|r| NodeId(r.0)),
        });
    }

    let out = ZirGraph { regions };
    let after = out.content_address();
    let steps = if changed {
        vec![RewriteStep {
            rule: RewriteRule::ConstFoldI64,
            before,
            after,
        }]
    } else {
        Vec::new()
    };
    Ok((
        out,
        RewriteCertificate {
            initial: before,
            final_addr: after,
            steps,
        },
    ))
}

fn eval_const_i64_node(node: &ZirNode, consts: &[Option<i64>]) -> Option<i64> {
    let pair = |a: NodeId, b: NodeId| {
        consts
            .get(a.0 as usize)
            .copied()
            .flatten()
            .zip(consts.get(b.0 as usize).copied().flatten())
    };
    match (node.op, node.inputs.as_slice()) {
        (ZirOp::ConstI64(v), []) => Some(v),
        (ZirOp::AddI64, [a, b]) => pair(*a, *b).and_then(|(x, y)| x.checked_add(y)),
        (ZirOp::SubI64, [a, b]) => pair(*a, *b).and_then(|(x, y)| x.checked_sub(y)),
        (ZirOp::MulI64, [a, b]) => pair(*a, *b).and_then(|(x, y)| x.checked_mul(y)),
        _ => None,
    }
}
