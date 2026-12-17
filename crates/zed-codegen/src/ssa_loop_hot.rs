//! Inter-procedural `O(V + E)` call-graph loop-reachability analysis (`0` `unsafe`).
//!
//! Identifies functions transitively called from any `Theta` loop body or
//! self-tail-recursive function so modular multi-function programs unlock
//! inline fast paths on hot loop-called helpers without bloating cold setup code.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ZirModule};

/// Maximum ZIR node count for a loop-reachable helper function to receive
/// speculative inline fast paths outside its own `Theta` / self-tail loops.
/// Prevents code-size and I-cache bloat in large straight-line orchestrators
/// while still specializing compact per-element / per-byte helpers.
const HOT_HELPER_MAX_NODES: usize = 256;

/// Precomputed `O(1)` lookup table of functions transitively reachable from a loop.
#[derive(Clone, Debug, Default)]
pub(crate) struct LoopHotFuncs {
    hot: Vec<bool>,
}

impl LoopHotFuncs {
    /// Computes loop-reachable functions for `zir` in deterministic `O(V + E)` time.
    #[must_use]
    pub(crate) fn build(zir: &ZirModule) -> Self {
        let n = zir.funcs.len();
        if n == 0 {
            return Self::default();
        }
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut hot = vec![false; n];
        let mut queue: Vec<usize> = Vec::new();
        let mut reg_stack: Vec<(RegionId, bool)> = Vec::new();

        for (fid, fdef) in zir.funcs.iter_enumerated() {
            let caller = fid.index();
            let self_rec = func_calls_self(zir, fdef.body, fid);
            reg_stack.clear();
            reg_stack.push((fdef.body, self_rec));
            while let Some((rid, in_loop)) = reg_stack.pop() {
                let Some(reg) = zir.regions.get(rid) else {
                    continue;
                };
                for &nid in &reg.nodes {
                    let Some(node) = zir.nodes.get(nid) else {
                        continue;
                    };
                    match node.kind {
                        NodeKind::Apply {
                            target: ApplyTarget::Direct(callee),
                        } => {
                            let ci = callee.index();
                            if ci < n {
                                adj[caller].push(ci);
                                if in_loop && !hot[ci] {
                                    hot[ci] = true;
                                    queue.push(ci);
                                }
                            }
                        }
                        NodeKind::Theta { body } => {
                            reg_stack.push((body, true));
                        }
                        NodeKind::Gamma { branches }
                        | NodeKind::ParBool { branches, .. }
                        | NodeKind::ParFork { branches, .. }
                        | NodeKind::DagSchedule {
                            chunks: branches, ..
                        } => {
                            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                                reg_stack.push((br, in_loop));
                            }
                        }
                        NodeKind::ElseHandle {
                            body,
                            arms,
                            default_arm,
                        } => {
                            reg_stack.push((body, in_loop));
                            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                                reg_stack.push((arm.handler, in_loop));
                            }
                            if let Some(def_rid) = default_arm {
                                reg_stack.push((def_rid, in_loop));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let mut head = 0usize;
        while head < queue.len() {
            let cur = queue[head];
            head += 1;
            for &callee in &adj[cur] {
                if !hot[callee] {
                    hot[callee] = true;
                    queue.push(callee);
                }
            }
        }
        for (fid, fdef) in zir.funcs.iter_enumerated() {
            let idx = fid.index();
            if hot[idx] && count_region_nodes(zir, fdef.body) > HOT_HELPER_MAX_NODES {
                hot[idx] = false;
            }
        }
        Self { hot }
    }

    /// Returns `true` when `fid` is transitively reachable from a loop body.
    #[inline]
    #[must_use]
    pub(crate) fn is_hot(&self, fid: Option<FuncId>) -> bool {
        fid.and_then(|f| self.hot.get(f.index()).copied())
            .unwrap_or(false)
    }
}

fn func_calls_self(zir: &ZirModule, root: RegionId, target_fid: FuncId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if callee == target_fid => return true,
                NodeKind::Theta { body } => stack.push(body),
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in zir.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(def_rid) = default_arm {
                        stack.push(def_rid);
                    }
                }
                _ => {}
            }
        }
    }
    false
}

fn count_region_nodes(zir: &ZirModule, root: RegionId) -> usize {
    let mut stack = vec![root];
    let mut total = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        total += reg.nodes.len();
        if total > HOT_HELPER_MAX_NODES {
            return total;
        }
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Theta { body } => stack.push(body),
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in zir.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(def_rid) = default_arm {
                        stack.push(def_rid);
                    }
                }
                _ => {}
            }
        }
    }
    total
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp};

    use super::*;

    #[test]
    fn loop_hot_funcs_empty_and_transitive_with_size_cap() {
        let empty = ModuleBuilder::new().finish();
        let empty_hot = LoopHotFuncs::build(&empty);
        assert!(!empty_hot.is_hot(None));

        let sp = Span::synthetic();
        let mut it = Interner::new();
        let f_small = it.intern("small_helper");
        let f_big = it.intern("big_helper");
        let f_cold = it.intern("cold_helper");
        let f_rec = it.intern("self_rec");
        let f_main = it.intern("main");
        let unk = EdgeFact::unknown();
        let p1 = [ParamSpec {
            name: None,
            fact: unk.clone(),
        }];
        let mut mb = ModuleBuilder::new();

        // small_helper: 2 nodes (<= 48)
        let (fs, rs, ps) = mb.begin_function(f_small, &p1, true, sp).unwrap();
        let (_, c1) = mb
            .emit_const(rs, ConstVal::Int(1.into()), unk.clone(), sp)
            .unwrap();
        let (_, add) = mb
            .emit_prim(rs, PrimOp::Add, &[ps[0], c1], unk.clone(), sp)
            .unwrap();
        mb.set_region_results(rs, &[add]).unwrap();

        // big_helper: > 48 nodes, calls small_helper
        let (fb, rb, pb) = mb.begin_function(f_big, &p1, true, sp).unwrap();
        for i in 0..(HOT_HELPER_MAX_NODES + 5) {
            let _ = mb.emit_const(rb, ConstVal::Int((i as i64).into()), unk.clone(), sp);
        }
        let (_, call_s) = mb
            .emit_apply(
                rb,
                ApplyTarget::Direct(fs),
                &[pb[0]],
                std::slice::from_ref(&unk),
                sp,
            )
            .unwrap();
        mb.set_region_results(rb, &[call_s[0]]).unwrap();

        // cold_helper: not called from any loop
        let (fc, rc, pc) = mb.begin_function(f_cold, &p1, true, sp).unwrap();
        mb.set_region_results(rc, &[pc[0]]).unwrap();

        // self_rec: calls itself and small_helper
        let (fr, rr, pr) = mb.begin_function(f_rec, &p1, true, sp).unwrap();
        let (_, r1) = mb
            .emit_apply(
                rr,
                ApplyTarget::Direct(fs),
                &[pr[0]],
                std::slice::from_ref(&unk),
                sp,
            )
            .unwrap();
        let (_, r2) = mb
            .emit_apply(
                rr,
                ApplyTarget::Direct(fr),
                &[r1[0]],
                std::slice::from_ref(&unk),
                sp,
            )
            .unwrap();
        mb.set_region_results(rr, &[r2[0]]).unwrap();

        // main: theta loop calling big_helper (transitively reaches small_helper) + cold_helper outside loop
        let (fm, rm, pm) = mb.begin_function(f_main, &p1, true, sp).unwrap();
        mb.set_entry(fm);
        let (_, _) = mb
            .emit_apply(
                rm,
                ApplyTarget::Direct(fc),
                &[pm[0]],
                std::slice::from_ref(&unk),
                sp,
            )
            .unwrap();
        let (tbody, tps) = mb
            .create_region(zed_zir::RegionKind::ThetaBody, &p1)
            .unwrap();
        let (_, tb_res) = mb
            .emit_apply(
                tbody,
                ApplyTarget::Direct(fb),
                &[tps[0]],
                std::slice::from_ref(&unk),
                sp,
            )
            .unwrap();
        let (_, cond) = mb
            .emit_const(tbody, ConstVal::Bool(false), unk.clone(), sp)
            .unwrap();
        mb.set_region_results(tbody, &[cond, tb_res[0]]).unwrap();
        let (_, tout) = mb
            .emit_theta(rm, tbody, &[pm[0]], std::slice::from_ref(&unk), sp)
            .unwrap();
        mb.set_region_results(rm, &[tout[0]]).unwrap();

        let zir = mb.finish();
        let hot = LoopHotFuncs::build(&zir);
        assert!(
            hot.is_hot(Some(fs)),
            "small loop-reachable helper must be hot"
        );
        assert!(!hot.is_hot(Some(fb)), "oversized helper must not be hot");
        assert!(!hot.is_hot(Some(fc)), "cold helper must not be hot");
        assert!(
            hot.is_hot(Some(fr)),
            "compact self-recursive fn must be hot"
        );
        assert!(
            !hot.is_hot(Some(fm)),
            "main itself is not called from a loop"
        );
        assert!(!hot.is_hot(None));
    }

    #[test]
    fn invalid_ids_defensive_skip() {
        let mut mb = ModuleBuilder::new();
        let sp = Span::synthetic();
        let mut it = Interner::new();
        let unk = EdgeFact::unknown();
        let (f0, r0, _) = mb.begin_function(it.intern("f0"), &[], true, sp).unwrap();
        let (f1, r1, _) = mb.begin_function(it.intern("f1"), &[], true, sp).unwrap();
        let (_, c0) = mb
            .emit_const(r0, ConstVal::Int(1.into()), unk.clone(), sp)
            .unwrap();
        mb.set_region_results(r0, &[c0]).unwrap();
        let (_, c1) = mb.emit_const(r1, ConstVal::Int(2.into()), unk, sp).unwrap();
        mb.set_region_results(r1, &[c1]).unwrap();
        let mut zir = mb.finish();
        zir.funcs.get_mut(f0).unwrap().body = RegionId(999);
        zir.regions
            .get_mut(r1)
            .unwrap()
            .nodes
            .push(zed_zir::NodeId(999));
        let hot = LoopHotFuncs::build(&zir);
        assert!(!hot.is_hot(Some(f0)));
        assert!(!hot.is_hot(Some(f1)));
    }
}
