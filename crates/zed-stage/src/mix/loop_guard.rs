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

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, EdgeFact, ElseArm, ForkMode, JoinMode, ModuleBuilder,
        ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, WorkQuantum, ZirType,
    };

    use super::*;

    #[test]
    fn mix_loop_guard_walks_gamma_parbool_else_theta_and_widens_varying_args() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let params: Vec<ParamSpec> = (0..6).map(|_| ParamSpec::new(int_f.clone())).collect();

        let mut b = ModuleBuilder::new();
        let fname = interner.intern("rec6_mix");
        let (fid, rid, pvals) = b.begin_function(fname, &params, true, sp).expect("begin");

        // Nested Gamma branch forwarding all 6 params into an ElseHandle + ParFork + Theta + self-call.
        let (g0, gp0) = b
            .create_region(RegionKind::GammaBranch, &params)
            .expect("g0");
        b.set_region_results(g0, &[gp0[0]]).expect("g0 res");

        let (g1, gp1) = b
            .create_region(RegionKind::GammaBranch, &params)
            .expect("g1");
        let (eb, ep) = b.create_region(RegionKind::ElseBody, &params).expect("eb");
        let (pf0, pp0) = b
            .create_region(RegionKind::ParForkBranch, &params)
            .expect("pf0");
        let (_, c1) = b
            .emit_const(pf0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
            .expect("c1");
        let (_, p2_next) = b
            .emit_prim(pf0, PrimOp::Sub, &[pp0[2], c1], int_f.clone(), sp)
            .expect("sub");
        let (_, call_outs) = b
            .emit_apply(
                pf0,
                ApplyTarget::Direct(fid),
                &[pp0[0], pp0[1], p2_next, pp0[3], pp0[4], pp0[5]],
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("self call");
        b.set_region_results(pf0, &call_outs).expect("pf0 res");

        let (pf1, pp1) = b
            .create_region(RegionKind::ParForkBranch, &params)
            .expect("pf1");
        b.set_region_results(pf1, &[pp1[0]]).expect("pf1 res");

        let (_, pf_outs) = b
            .emit_par_fork(
                eb,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Always,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &ep,
                    branches: &[pf0, pf1],
                    branch_quanta: vec![WorkQuantum::ZERO, WorkQuantum::ZERO],
                    out_facts: &[int_f.clone(), int_f.clone()],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("par_fork");
        b.set_region_results(eb, &[pf_outs[0]]).expect("eb res");

        let (eh, ehp) = b
            .create_region(RegionKind::ElseHandler, &params)
            .expect("eh");
        let (tb, tp) = b
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
            .expect("tb");
        let (_, fls) = b
            .emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)
            .expect("false");
        b.set_region_results(tb, &[fls, tp[0]]).expect("tb res");
        let (_, th_outs) = b
            .emit_theta(eh, tb, &[ehp[0]], std::slice::from_ref(&int_f), sp)
            .expect("theta");
        b.set_region_results(eh, &th_outs).expect("eh res");

        let atom_err = interner.intern("err");
        let (_, el_outs) = b
            .emit_else_handle(
                g1,
                eb,
                &[ElseArm {
                    atom: atom_err,
                    handler: eh,
                }],
                None,
                &gp1,
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("else");
        b.set_region_results(g1, &el_outs).expect("g1 res");

        let (_, c0) = b
            .emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
            .expect("c0");
        let (_, cond) = b
            .emit_prim(rid, PrimOp::Le, &[pvals[2], c0], bool_f.clone(), sp)
            .expect("cond");
        let (_, g_outs) = b
            .emit_gamma(
                rid,
                cond,
                &pvals,
                &[g0, g1],
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("gamma");
        b.set_region_results(rid, &g_outs).expect("root res");

        // Also add a small (< 4 param) and non-recursive 6-param function to cover None paths.
        let (small_fid, srid, spvals) = b
            .begin_function(
                interner.intern("small2"),
                &[ParamSpec::new(int_f.clone())],
                true,
                sp,
            )
            .expect("small");
        b.set_region_results(srid, &[spvals[0]]).expect("small res");

        let (nr_fid, nrid, npvals) = b
            .begin_function(interner.intern("nonrec6"), &params, true, sp)
            .expect("nonrec6");
        b.set_region_results(nrid, &[npvals[0]]).expect("nr res");

        let m = b.finish();
        assert_eq!(self_varying_loop_params(&m, small_fid), None);
        assert_eq!(self_varying_loop_params(&m, nr_fid), None);
        assert_eq!(
            self_varying_loop_params(&m, fid),
            Some(vec![false, false, true, false, false, false])
        );

        let mut args = vec![
            SpecArg::Const(ConstVal::Int(Int::from(10))),
            SpecArg::Const(ConstVal::Int(Int::from(20))),
            SpecArg::Const(ConstVal::Int(Int::from(5))),
            SpecArg::Dynamic,
            SpecArg::Const(ConstVal::Int(Int::from(40))),
            SpecArg::Const(ConstVal::Int(Int::from(50))),
        ];
        widen_mix_self_varying_loop_args(&m, fid, &mut args);
        assert_eq!(args[0], SpecArg::Const(ConstVal::Int(Int::from(10))));
        assert_eq!(args[2], SpecArg::Dynamic);
        assert_eq!(args[3], SpecArg::Dynamic);
    }
}
