//! Bounded integer range-pattern expansion and `@cryptosafe` scope guards
//! for [`super::collect_switch_chain`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstVal, IdSpan, ModuleRcPlan, NodeId, NodeKind, PrimOp, RcOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType,
};

use crate::abi_map::SsaVal;

use super::{
    ScrutineeSource, SwitchAnalysisCtx, const_i64_in_region, def_node_of, resolve_scrutinee,
};

/// Maximum number of integer keys expanded from a single range predicate (`lo..=hi` / `lo..<hi`).
pub(super) const MAX_RANGE_EXPAND_WIDTH: i128 = 256;

/// Hard upper bound on total expanded keys across a single collapsed switch chain.
pub(super) const MAX_SWITCH_EXPANDED_KEYS: usize = 4096;

#[derive(Clone, Copy)]
enum IntBound {
    Lower(i64),
    Upper(i64),
}

fn extract_cmp_bound(
    ctx: &SwitchAnalysisCtx<'_>,
    region: RegionId,
    vid: ValueId,
    is_root: bool,
    aliases: &FastHashMap<ValueId, ValueId>,
    nodes: &mut Vec<NodeId>,
) -> Option<(ScrutineeSource, IntBound)> {
    let zir = ctx.zir;
    let nid = zir
        .values
        .get(vid)
        .filter(|v| v.region == region)
        .and_then(def_node_of)?;
    let NodeKind::Prim(op) = zir.nodes.get(nid).map(|n| n.kind)? else {
        return None;
    };
    let inputs = zir.node_inputs(nid).unwrap_or(&[]);
    if inputs.len() != 2 {
        return None;
    }
    let (raw_scrut_vid, c_nid, bound) = match (
        const_i64_in_region(zir, region, inputs[1]),
        const_i64_in_region(zir, region, inputs[0]),
    ) {
        (Some((cn, k)), None) => {
            let b = match op {
                PrimOp::Ge => IntBound::Lower(k),
                PrimOp::Gt => IntBound::Lower(k.checked_add(1)?),
                PrimOp::Le => IntBound::Upper(k),
                PrimOp::Lt => IntBound::Upper(k.checked_sub(1)?),
                _ => return None,
            };
            (inputs[0], cn, b)
        }
        (None, Some((cn, k))) => {
            let b = match op {
                PrimOp::Le => IntBound::Lower(k),
                PrimOp::Lt => IntBound::Lower(k.checked_add(1)?),
                PrimOp::Ge => IntBound::Upper(k),
                PrimOp::Gt => IntBound::Upper(k.checked_sub(1)?),
                _ => return None,
            };
            (inputs[1], cn, b)
        }
        _ => return None,
    };
    let scrut_vid = aliases
        .get(&raw_scrut_vid)
        .copied()
        .unwrap_or(raw_scrut_vid);
    let is_static_int = matches!(ctx.val_map.get(scrut_vid), Some(SsaVal::I64(_)))
        || zir
            .edge_fact(scrut_vid)
            .is_some_and(|f| f.ty == ZirType::Int);
    if !is_static_int {
        return None;
    }
    nodes.push(nid);
    nodes.extend(c_nid);
    let scrut = resolve_scrutinee(zir, region, scrut_vid, is_root, nodes)?;
    Some((scrut, bound))
}

/// Recognizes a bounded integer range predicate `And(lo_cmp, hi_cmp)` (in either
/// operand order, inclusive or half-open) on a single statically-`Int` scrutinee
/// and expands compact ranges (`width <= 256`) into concrete `i64` switch keys.
pub(super) fn analyze_range_pred(
    ctx: &SwitchAnalysisCtx<'_>,
    region: RegionId,
    lhs: ValueId,
    rhs: ValueId,
    is_root: bool,
    aliases: &FastHashMap<ValueId, ValueId>,
    nodes: &mut Vec<NodeId>,
) -> Option<(ScrutineeSource, Vec<i64>)> {
    let (s_lhs, b_lhs) = extract_cmp_bound(ctx, region, lhs, is_root, aliases, nodes)?;
    let (s_rhs, b_rhs) = extract_cmp_bound(ctx, region, rhs, is_root, aliases, nodes)?;
    if s_lhs != s_rhs {
        return None;
    }
    let (lo, hi) = match (b_lhs, b_rhs) {
        (IntBound::Lower(l), IntBound::Upper(h)) | (IntBound::Upper(h), IntBound::Lower(l)) => {
            (l, h)
        }
        _ => return None,
    };
    if lo > hi {
        return None;
    }
    let width = i128::from(hi) - i128::from(lo) + 1;
    if width > MAX_RANGE_EXPAND_WIDTH {
        return None;
    }
    let keys: Vec<i64> = (lo..=hi).collect();
    Some((s_lhs, keys))
}

/// Recognizes a compact, non-negated, non-constant-time static `TestIntervalSet`
/// predicate (`PrimOp::RangeContains(spec_const, scrut)`) on a statically-`Int`
/// scrutinee (`total_len <= MAX_RANGE_EXPAND_WIDTH`) and expands its intervals
/// into concrete `i64` switch keys for unified multi-arm `.rodata` LUT lowering.
pub(super) fn analyze_interval_set_pred(
    ctx: &SwitchAnalysisCtx<'_>,
    region: RegionId,
    spec_vid: ValueId,
    raw_scrut_vid: ValueId,
    is_root: bool,
    aliases: &FastHashMap<ValueId, ValueId>,
    nodes: &mut Vec<NodeId>,
) -> Option<(ScrutineeSource, Vec<i64>)> {
    let zir = ctx.zir;
    let spec = zed_zir::decode_test_interval_set_value(zir, spec_vid)?;
    if spec.negated || spec.constant_time || spec.total_len() > MAX_RANGE_EXPAND_WIDTH as u128 {
        return None;
    }
    let scrut_vid = aliases
        .get(&raw_scrut_vid)
        .copied()
        .unwrap_or(raw_scrut_vid);
    let is_static_int = matches!(ctx.val_map.get(scrut_vid), Some(SsaVal::I64(_)))
        || zir
            .edge_fact(scrut_vid)
            .is_some_and(|f| f.ty == ZirType::Int);
    if !is_static_int {
        return None;
    }
    if let Some(spec_nid) = zir
        .values
        .get(spec_vid)
        .filter(|v| v.region == region)
        .and_then(def_node_of)
    {
        nodes.push(spec_nid);
    }
    let scrut = resolve_scrutinee(zir, region, scrut_vid, is_root, nodes)?;
    let mut keys = Vec::with_capacity(spec.total_len() as usize);
    for iv in &spec.intervals {
        keys.extend(iv.lo..=iv.hi);
    }
    Some((scrut, keys))
}

fn push_child_regions(zir: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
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
            if let Some(def) = default_arm {
                stack.push(def);
            }
        }
        _ => {}
    }
}

fn scan_region_tree_for_root_and_crypto(
    zir: &ZirModule,
    start_rid: RegionId,
    target_rid: RegionId,
    crypto_nodes: &FastHashSet<NodeId>,
) -> (bool, bool) {
    let mut stack = vec![start_rid];
    let mut seen: FastHashSet<RegionId> = FastHashSet::default();
    let mut found_target = false;
    let mut has_crypto = false;
    while let Some(rid) = stack.pop() {
        if !seen.insert(rid) {
            continue;
        }
        if rid == target_rid {
            found_target = true;
            if has_crypto {
                return (true, true);
            }
        }
        for &nid in zir.regions.get(rid).map_or(&[][..], |r| r.nodes.as_slice()) {
            if crypto_nodes.contains(&nid) {
                has_crypto = true;
            }
            if let Some(kind) = zir.nodes.get(nid).map(|n| n.kind) {
                if matches!(
                    kind,
                    NodeKind::ParBool {
                        full_scan: true,
                        ..
                    }
                ) {
                    has_crypto = true;
                }
                if found_target && has_crypto {
                    return (true, true);
                }
                push_child_regions(zir, kind, &mut stack);
            }
        }
    }
    (found_target, has_crypto)
}

/// Precomputes the set of all regions enclosed in any `@cryptosafe` function
/// (or returns `(true, empty)` when a module-wide `cryptosafe_padded_bound`
/// theta plan applies) in a single `O(|funcs| + |regions| + |nodes|)` pass.
pub(crate) fn collect_cryptosafe_switch_regions(zir: &ZirModule) -> (bool, FastHashSet<RegionId>) {
    if zir
        .theta_plans
        .iter()
        .any(|t| t.key_only_split.cryptosafe_padded_bound.is_some())
    {
        return (true, FastHashSet::default());
    }
    let crypto_nodes: FastHashSet<NodeId> = zir
        .par_fork_plans
        .iter()
        .filter(|p| p.cryptosafe)
        .map(|p| p.node)
        .collect();
    let mut ct_regions: FastHashSet<RegionId> = FastHashSet::default();
    let mut stack: Vec<RegionId> = Vec::new();
    let mut func_regions: Vec<RegionId> = Vec::new();
    let mut seen: FastHashSet<RegionId> = FastHashSet::default();
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        stack.clear();
        func_regions.clear();
        seen.clear();
        let mut has_crypto = zir.is_cryptosafe_func(fid);
        stack.push(fdef.body);
        while let Some(rid) = stack.pop() {
            if !seen.insert(rid) {
                continue;
            }
            func_regions.push(rid);
            for &nid in zir.regions.get(rid).map_or(&[][..], |r| r.nodes.as_slice()) {
                if crypto_nodes.contains(&nid) {
                    has_crypto = true;
                }
                if let Some(kind) = zir.nodes.get(nid).map(|n| n.kind) {
                    if matches!(
                        kind,
                        NodeKind::ParBool {
                            full_scan: true,
                            ..
                        }
                    ) {
                        has_crypto = true;
                    }
                    push_child_regions(zir, kind, &mut stack);
                }
            }
        }
        if has_crypto {
            ct_regions.extend(func_regions.iter().copied());
        }
    }
    (false, ct_regions)
}

/// Returns `true` when `root_rid`'s enclosing function carries any ZIR `@cryptosafe`
/// marker (`ParBool { full_scan: true }`, `ParForkPlan { cryptosafe: true }`, or
/// `ThetaLoopPlan` with `cryptosafe_padded_bound`), forbidding secret-indexed
/// `.rodata` LUT loads and `br_table` indirect jumps.
pub(crate) fn is_cryptosafe_switch_scope(zir: &ZirModule, root_rid: RegionId) -> bool {
    if zir
        .theta_plans
        .iter()
        .any(|t| t.key_only_split.cryptosafe_padded_bound.is_some())
    {
        return true;
    }
    let crypto_nodes: FastHashSet<NodeId> = zir
        .par_fork_plans
        .iter()
        .filter(|p| p.cryptosafe)
        .map(|p| p.node)
        .collect();
    if zir
        .regions
        .get(root_rid)
        .is_some_and(|r| r.kind == RegionKind::Function)
    {
        if zir
            .funcs
            .iter_enumerated()
            .any(|(fid, fdef)| fdef.body == root_rid && zir.is_cryptosafe_func(fid))
        {
            return true;
        }
        return scan_region_tree_for_root_and_crypto(zir, root_rid, root_rid, &crypto_nodes).1;
    }
    zir.funcs
        .iter_enumerated()
        .find_map(|(fid, fdef)| {
            let (found, has_crypto) =
                scan_region_tree_for_root_and_crypto(zir, fdef.body, root_rid, &crypto_nodes);
            found.then_some(has_crypto || zir.is_cryptosafe_func(fid))
        })
        .unwrap_or(false)
}

pub(super) fn unwrap_close_guard(
    ctx: &SwitchAnalysisCtx<'_>,
    branches: IdSpan,
    tag_p: ValueId,
) -> Option<ValueId> {
    let brs = ctx.zir.gamma_branches(branches).unwrap_or(&[]);
    let ok = brs.len() == 2
        && region_is_const_bool(ctx.zir, ctx.rc, brs[0], false)
        && region_is_const_bool(ctx.zir, ctx.rc, brs[1], true);
    ok.then_some(tag_p)
}

fn region_is_const_bool(zir: &ZirModule, rc: &ModuleRcPlan, rid: RegionId, want: bool) -> bool {
    zir.regions.get(rid).zip(rc.region(rid)).is_some_and(|(reg, rplan)| {
        let no_outer = |ops: &[RcOp]| {
            ops.iter().all(|&op| {
                matches!(op, RcOp::Dup(v) | RcOp::Drop(v) if zir.values.get(v).is_some_and(|val| val.region == rid))
            })
        };
        let nodes_ok = rplan.node_order.iter().all(|&nid| {
            let kind_ok = zir.nodes.get(nid).is_some_and(|n| {
                matches!(
                    n.kind,
                    NodeKind::Const(_)
                        | NodeKind::Prim(
                            PrimOp::AtomPayload | PrimOp::TupleGet(_) | PrimOp::RecordGet(_)
                        )
                )
            });
            let rc_ok = rc
                .node(nid)
                .is_none_or(|o| no_outer(&o.pre) && no_outer(&o.post));
            kind_ok && rc_ok
        });
        let res_ok = reg
            .results
            .first()
            .and_then(|&v| zir.values.get(v))
            .and_then(def_node_of)
            .is_some_and(|dn| {
                matches!(
                    zir.nodes.get(dn).map(|n| n.kind),
                    Some(NodeKind::Const(cid)) if matches!(zir.const_val(cid), Some(ConstVal::Bool(b)) if *b == want)
                )
            });
        reg.params.is_empty()
            && reg.results.len() == 1
            && no_outer(&rplan.entry_ops)
            && no_outer(&rplan.exit_ops)
            && nodes_ok
            && res_ok
    })
}

#[cfg(test)]
mod c5_range_tests {
    use super::*;
    use zed_intern::SymId;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParBoolOp, RegionKind, ZirType};

    #[test]
    fn scan_region_tree_detects_full_scan_par_bool_and_else_handle() {
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let (fr, _) = b.create_region(RegionKind::Function, &[]).unwrap();
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).unwrap();
        let (eh, _) = b.create_region(RegionKind::ElseHandler, &[]).unwrap();
        let (ed, _) = b.create_region(RegionKind::ElseHandler, &[]).unwrap();
        let (_, c1) = b
            .emit_const(eb, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)
            .unwrap();
        let (pb0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, cp) = b
            .emit_const(
                pb0,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )
            .unwrap();
        b.set_region_results(pb0, &[cp]).unwrap();
        let _ = b.emit_par_bool(
            eb,
            ParBoolOp::And,
            true,
            &[],
            &[pb0],
            EdgeFact::typed(ZirType::Bool),
            sp,
        );
        b.set_region_results(eb, &[c1]).unwrap();
        let (_, c2) = b
            .emit_const(
                eh,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )
            .unwrap();
        b.set_region_results(eh, &[c2]).unwrap();
        let (_, c3) = b
            .emit_const(
                ed,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )
            .unwrap();
        b.set_region_results(ed, &[c3]).unwrap();
        let (_, er) = b
            .emit_else_handle(
                fr,
                eb,
                &[ElseArm {
                    atom: SymId(1),
                    handler: eh,
                }],
                Some(ed),
                &[],
                &[EdgeFact::typed(ZirType::Bool)],
                sp,
            )
            .unwrap();
        b.set_region_results(fr, &[er[0]]).unwrap();
        let _ = b.add_function(SymId(1), fr, true, sp).unwrap();
        let m = b.finish();
        let empty = FastHashSet::default();
        assert_eq!(
            scan_region_tree_for_root_and_crypto(&m, fr, pb0, &empty),
            (true, true)
        );
        assert_eq!(
            scan_region_tree_for_root_and_crypto(&m, fr, eh, &empty),
            (true, true)
        );
        let (all_ct, ct_regs) = collect_cryptosafe_switch_regions(&m);
        assert!(!all_ct);
        assert!(ct_regs.contains(&pb0));
    }
}
