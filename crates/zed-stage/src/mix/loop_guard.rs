//! Loop-preserving specialization guard for self-tail-recursive functions.
//!
//! When `mix` specializes a non-trivial self-recursive function whose call site
//! supplies dynamic arguments alongside static loop-varying accumulators or
//! counters, specializing on the self-varying parameters splits a single
//! self-tail-recursive loop into a multi-function mutual-recursion cycle,
//! defeating backend tail-loop lowering. This module detects self-varying
//! parameters so `mix` widens them at the entry specialization boundary.

use crate::spec::SpecArg;
use zed_hash::FastHashMap;
use zed_zir::{ApplyTarget, FuncId, NodeKind, ZirModule};

/// Returns per-parameter self-variation flags for a non-trivial self-recursive
/// function (`>= 4` params and `>= 40` nodes, or `>= 6` params), so specializing a
/// runtime loop on dynamic inputs preserves its single-function self-tail-call loop
/// instead of splitting it into a multi-function mutual-recursion cycle.
pub(crate) fn self_varying_loop_params(src: &ZirModule, callee: FuncId) -> Option<Vec<bool>> {
    let fdef = src.funcs.get(callee)?;
    let root_reg = src.regions.get(fdef.body)?;
    let arity = root_reg.params.len();
    if arity < 4 {
        return None;
    }
    let mut param_idx = FastHashMap::default();
    for (i, &p) in root_reg.params.iter().enumerate() {
        param_idx.insert(p, i);
    }
    let mut varying = vec![false; arity];
    let mut has_self_call = false;
    let mut node_count = 0usize;
    let mut work = vec![fdef.body];
    while let Some(rid) = work.pop() {
        let Some(reg) = src.regions.get(rid) else {
            continue;
        };
        node_count += reg.nodes.len();
        for &nid in &reg.nodes {
            let Some(node) = src.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(target),
                } if target == callee => {
                    has_self_call = true;
                    let ins = src.node_inputs(nid).unwrap_or(&[]);
                    for (i, v) in varying.iter_mut().enumerate() {
                        if ins.get(i).and_then(|val| param_idx.get(val)) != Some(&i) {
                            *v = true;
                        }
                    }
                }
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. } => {
                    let fwd = src.node_inputs(nid).unwrap_or(&[]);
                    let fwd_args = if matches!(node.kind, NodeKind::Gamma { .. }) {
                        fwd.get(1..).unwrap_or(&[])
                    } else {
                        fwd
                    };
                    for &br in src.gamma_branches(branches).unwrap_or(&[]) {
                        propagate_region_params(src, br, fwd_args, &mut param_idx);
                        work.push(br);
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    let fwd = src.node_inputs(nid).unwrap_or(&[]);
                    for br in std::iter::once(body)
                        .chain(src.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler))
                        .chain(default_arm)
                    {
                        propagate_region_params(src, br, fwd, &mut param_idx);
                        work.push(br);
                    }
                }
                NodeKind::Theta { body } => work.push(body),
                _ => {}
            }
        }
    }
    if has_self_call && (arity >= 6 || node_count >= 40) {
        Some(varying)
    } else {
        None
    }
}

/// Propagates root-parameter identity mappings into a nested region's parameters.
fn propagate_region_params(
    src: &ZirModule,
    region: zed_zir::RegionId,
    fwd_args: &[zed_zir::ValueId],
    param_idx: &mut FastHashMap<zed_zir::ValueId, usize>,
) {
    if let Some(breg) = src.regions.get(region) {
        for (&bp, &fv) in breg.params.iter().zip(fwd_args) {
            if let Some(&pi) = param_idx.get(&fv) {
                param_idx.insert(bp, pi);
            }
        }
    }
}

/// Widens self-varying loop parameters to `Dynamic` on dynamic calls in ZIR `mix`.
pub(crate) fn widen_mix_self_varying_loop_args(
    src: &ZirModule,
    callee: FuncId,
    raw_args: &mut [SpecArg],
) {
    if raw_args.iter().any(SpecArg::is_dynamic)
        && let Some(varying) = self_varying_loop_params(src, callee)
    {
        for (slot, is_var) in raw_args.iter_mut().zip(varying) {
            if is_var {
                *slot = SpecArg::Dynamic;
            }
        }
    }
}
