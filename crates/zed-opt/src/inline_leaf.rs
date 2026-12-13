//! Small leaf direct-call inliner (`Wave O17`, `O(V + E)`).
//!
//! Inlines direct `Apply` calls to small, loop-free, non-recursive leaf
//! functions (such as `xs[i] else #outOfBounds -> 0.0` accessors, elementwise
//! math helpers, and tiny scalar/vector wrappers) directly into their callers.
//! Exposing `ElseHandle(ArrayGet)` and `f64`/`i64` arithmetic inside enclosing
//! `Theta` loops unlocks `gamma_refine`, `theta_licm`, `proof_taint` unboxing,
//! `ssa_flat_else` fusion, and `ssa_flat_licm` pre-header hoisting without
//! special-casing any workload.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, validate_module,
};

use crate::laws::clone::inline_region_into;
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};

/// Maximum total ZIR nodes (across nested `Gamma`/`ElseHandle` regions) for a
/// leaf callee to qualify for direct-call inlining.
pub const MAX_LEAF_INLINE_NODES: usize = 24;

/// Maximum total cloned nodes added to any single caller function per round.
pub const MAX_INLINED_NODES_PER_FUNC: usize = 512;

/// Maximum number of bottom-up inlining rounds (handles 2-level wrappers such
/// as `f -> g -> leaf` while remaining strictly bounded and terminating).
const MAX_INLINE_ROUNDS: usize = 2;

/// Summary counters returned by [`inline_small_leaf_calls`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InlineLeafReport {
    /// Number of direct `Apply` call sites replaced by inlined leaf bodies.
    pub calls_inlined: usize,
    /// Number of distinct caller functions modified.
    pub callers_updated: usize,
}

fn is_special_func(module: &ZirModule, fid: FuncId) -> bool {
    if module.intrinsic_of(fid).is_some()
        || module.is_cryptosafe_func(fid)
        || module.memoized_funcs.contains(&fid)
    {
        return true;
    }
    for fi in &module.foreign_imports {
        if fi.func == fid {
            return true;
        }
    }
    for tv in &module.tier_variants {
        if tv.base_func == fid || tv.variant_func == fid {
            return true;
        }
    }
    for t in &module.linalg_tags {
        if t.func == fid {
            return true;
        }
    }
    for s in &module.ad_sites {
        if s.func == fid || s.primal_func == fid {
            return true;
        }
    }
    false
}

fn is_inlineable_prim(op: PrimOp) -> bool {
    !matches!(
        op,
        PrimOp::RtCompile
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
            | PrimOp::StoreOp
            | PrimOp::ParFold
            | PrimOp::DbspApply
    )
}

/// Returns `Some(total_nodes)` if `fid` is a small, loop-free, non-recursive
/// leaf function safe to inline at direct call sites.
pub(crate) fn leaf_inline_cost(module: &ZirModule, fid: FuncId) -> Option<usize> {
    if is_special_func(module, fid) || module.entry == Some(fid) {
        return None;
    }
    let fdef = module.funcs.get(fid)?;
    let root_reg = module.regions.get(fdef.body)?;
    if root_reg.results.is_empty() {
        return None;
    }
    let mut stack = vec![fdef.body];
    let mut total_nodes = 0usize;
    while let Some(rid) = stack.pop() {
        let reg = module.regions.get(rid)?;
        for &nid in &reg.nodes {
            total_nodes += 1;
            if total_nodes > MAX_LEAF_INLINE_NODES {
                return None;
            }
            match module.nodes.get(nid)?.kind {
                NodeKind::LoadParam { .. } | NodeKind::Const(_) | NodeKind::Return => {}
                NodeKind::Prim(op) if is_inlineable_prim(op) => {}
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(def) = default_arm {
                        stack.push(def);
                    }
                }
                _ => return None,
            }
        }
    }
    Some(total_nodes)
}

fn collect_func_regions(module: &ZirModule, root: RegionId) -> Vec<RegionId> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        out.push(rid);
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                match node.kind {
                    NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                    NodeKind::Gamma { branches }
                    | NodeKind::ParBool { branches, .. }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::DagSchedule {
                        chunks: branches, ..
                    } => stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[])),
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push(body);
                        for arm in module.else_arms(arms).unwrap_or(&[]) {
                            stack.push(arm.handler);
                        }
                        if let Some(def) = default_arm {
                            stack.push(def);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

struct InlineSite {
    region: RegionId,
    call_nid: NodeId,
    callee_body: RegionId,
    inputs: Vec<ValueId>,
    outputs: Vec<ValueId>,
}

fn collect_inline_sites(
    module: &ZirModule,
    leaf_costs: &[Option<usize>],
) -> (Vec<InlineSite>, usize) {
    let mut sites = Vec::new();
    let mut callers_updated = 0usize;
    for (caller_fid, fdef) in module.funcs.iter_enumerated() {
        if module.is_cryptosafe_func(caller_fid) {
            continue;
        }
        let mut added_nodes = 0usize;
        let mut caller_touched = false;
        for rid in collect_func_regions(module, fdef.body) {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(NodeKind::Apply {
                    target: ApplyTarget::Direct(callee_fid),
                }) = module.nodes.get(nid).map(|n| n.kind)
                else {
                    continue;
                };
                if callee_fid == caller_fid {
                    continue;
                }
                let Some(cost) = leaf_costs.get(callee_fid.index()).copied().flatten() else {
                    continue;
                };
                if added_nodes + cost > MAX_INLINED_NODES_PER_FUNC {
                    continue;
                }
                let Some(callee_def) = module.funcs.get(callee_fid) else {
                    continue;
                };
                let Some(callee_reg) = module.regions.get(callee_def.body) else {
                    continue;
                };
                let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
                let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
                if inputs.len() != callee_reg.params.len()
                    || outputs.len() != callee_reg.results.len()
                {
                    continue;
                }
                added_nodes += cost;
                caller_touched = true;
                sites.push(InlineSite {
                    region: rid,
                    call_nid: nid,
                    callee_body: callee_def.body,
                    inputs,
                    outputs,
                });
            }
        }
        if caller_touched {
            callers_updated += 1;
        }
    }
    (sites, callers_updated)
}

fn run_one_round(module: &mut ZirModule) -> (usize, usize) {
    let leaf_costs: Vec<Option<usize>> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, _)| leaf_inline_cost(module, fid))
        .collect();
    let (sites, callers_updated) = collect_inline_sites(module, &leaf_costs);
    if sites.is_empty() {
        return (0, 0);
    }
    let mut candidate = module.clone();
    let idx = ModuleIndex::build(&candidate);
    let mut batch = RewriteBatch::new(&candidate, usize::MAX);
    let mut inlined_count = 0usize;
    for site in sites {
        let resolved_in: Vec<ValueId> = site.inputs.iter().map(|&v| batch.resolve(v)).collect();
        let new_outs = inline_region_into(
            &mut batch,
            &mut candidate,
            &idx,
            site.callee_body,
            site.region,
            Some(site.call_nid),
            &resolved_in,
        );
        if new_outs.len() == site.outputs.len() {
            for (&old_o, &new_o) in site.outputs.iter().zip(new_outs.iter()) {
                batch.substitute(old_o, new_o);
            }
            batch.mark_dead(site.call_nid);
            inlined_count += 1;
        }
    }
    if inlined_count == 0 {
        return (0, 0);
    }
    match compact_module(&mut candidate, &mut batch)
        .ok()
        .filter(|compacted| validate_module(compacted).is_ok())
    {
        Some(compacted) => {
            *module = compacted;
            (inlined_count, callers_updated)
        }
        None => (0, 0),
    }
}

/// Inlines direct calls to small, loop-free, non-recursive leaf functions in
/// `module` (up to 2 bounded rounds), validating the compacted ZIR before
/// committing each round.
pub fn inline_small_leaf_calls(module: &mut ZirModule) -> InlineLeafReport {
    if !module.ddg_ranks.is_empty() {
        return InlineLeafReport::default();
    }
    let mut report = InlineLeafReport::default();
    for _ in 0..MAX_INLINE_ROUNDS {
        let (calls, callers) = run_one_round(module);
        if calls == 0 {
            break;
        }
        report.calls_inlined += calls;
        report.callers_updated += callers;
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DdgEdgeRank, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
        TierVariantEntry, ValueDdgRank, ZirAdKind, ZirAdSite, ZirFfiPrim, ZirForeignImport,
        ZirLinalgOp, ZirLinalgTag, ZirType, validate_module,
    };

    type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;
    fn sp() -> Span {
        Span::new(
            zed_span::FileId(0),
            zed_span::BytePos(0),
            zed_span::BytePos(0),
        )
    }
    fn fi() -> EdgeFact {
        EdgeFact::typed(ZirType::Int)
    }
    fn ps() -> ParamSpec {
        ParamSpec::new(fi())
    }

    fn build_leaf(with_default_else: bool, with_crypto: bool) -> TRes<(ZirModule, FuncId, FuncId)> {
        let mut intr = Interner::new();
        let mut b = ModuleBuilder::new();
        let (lf, lr, lpv) = b.begin_function(intr.intern("leaf"), &[ps()], false, sp())?;
        let res = if with_default_else {
            let (body_r, bp) = b.create_region(RegionKind::ElseBody, &[ps()])?;
            b.set_region_results(body_r, &[bp[0]])?;
            let (arm_r, _) = b.create_region(RegionKind::ElseHandler, &[ps(), ps()])?;
            let (_, o) = b.emit_const(arm_r, ConstVal::Int(Int::from(1)), fi(), sp())?;
            b.set_region_results(arm_r, &[o])?;
            let (def_r, _) = b.create_region(RegionKind::ElseHandler, &[ps(), ps()])?;
            let (_, z) = b.emit_const(def_r, ConstVal::Int(Int::from(0)), fi(), sp())?;
            b.set_region_results(def_r, &[z])?;
            let arms = [ElseArm {
                atom: intr.intern("bad"),
                handler: arm_r,
            }];
            b.emit_else_handle(lr, body_r, &arms, Some(def_r), &[lpv[0]], &[fi()], sp())?
                .1[0]
        } else {
            let (_, one) = b.emit_const(lr, ConstVal::Int(Int::from(1)), fi(), sp())?;
            b.emit_prim(lr, PrimOp::Add, &[lpv[0], one], fi(), sp())?.1
        };
        b.set_region_results(lr, &[res])?;
        let (mf, mr, mpv) = b.begin_function(intr.intern("main"), &[ps()], true, sp())?;
        let (_, outs) = b.emit_apply(mr, ApplyTarget::Direct(lf), &[mpv[0]], &[fi()], sp())?;
        b.set_region_results(mr, &outs)?;
        b.set_entry(mf);
        let mut m = b.finish();
        if with_crypto {
            m.cryptosafe_funcs.push(mf);
        }
        Ok((m, lf, mf))
    }

    #[test]
    fn inline_leaf_covers_else_default_ddg_skip_cryptosafe_and_special_guards() -> TRes {
        let (mut m, lf, mf) = build_leaf(true, false)?;
        validate_module(&m)?;
        assert!(leaf_inline_cost(&m, lf).is_some());
        let rep = inline_small_leaf_calls(&mut m);
        assert_eq!((rep.calls_inlined, rep.callers_updated), (1, 1));

        let (mut m_ddg, _, _) = build_leaf(false, false)?;
        m_ddg.ddg_ranks.push(ValueDdgRank {
            value: ValueId(0),
            source: None,
            edge_rank: DdgEdgeRank::Tier1Static,
            version_rank: Default::default(),
        });
        assert_eq!(inline_small_leaf_calls(&mut m_ddg).calls_inlined, 0);

        let (mut m_cs, _, _) = build_leaf(false, true)?;
        assert_eq!(inline_small_leaf_calls(&mut m_cs).calls_inlined, 0);

        let (mut m_ad, leaf_ad, _) = build_leaf(false, false)?;
        m_ad.ad_sites.push(ZirAdSite {
            func: mf,
            primal_func: leaf_ad,
            kind: ZirAdKind::Vjp,
            axis: 0,
            use_reals: false,
            kinks_zero: false,
            checkpoints: None,
            steps: None,
            lowered: false,
        });
        assert!(leaf_inline_cost(&m_ad, leaf_ad).is_none());

        let (mut m_tv, leaf_tv, _) = build_leaf(false, false)?;
        m_tv.tier_variants.push(TierVariantEntry {
            base_func: leaf_tv,
            tier_idx: 0,
            variant_func: mf,
        });
        assert!(leaf_inline_cost(&m_tv, leaf_tv).is_none());

        let (mut m_la, leaf_la, _) = build_leaf(false, false)?;
        let sym = Interner::new().intern("err");
        m_la.linalg_tags.push(ZirLinalgTag {
            func: leaf_la,
            op: ZirLinalgOp::MatmulDense {
                m: None,
                k: None,
                n: None,
                swizzle: None,
            },
            layout: None,
            dim_mismatch_atom: sym,
            singular_atom: sym,
        });
        assert!(leaf_inline_cost(&m_la, leaf_la).is_none());

        let (mut m_fi, leaf_fi, _) = build_leaf(false, false)?;
        m_fi.foreign_imports.push(ZirForeignImport {
            func: leaf_fi,
            library: "m".into(),
            symbol: "sin".into(),
            isolated: false,
            commutes_all: false,
            params: vec![],
            param_consumes: vec![],
            ret: ZirFfiPrim::I64,
            ret_must_consume: false,
            release_symbol: None,
            lost_atom: u32::MAX,
            signal_atom: u32::MAX,
            exit_atom: u32::MAX,
            none_atom: u32::MAX,
            ret_refinement: None,
        });
        assert!(leaf_inline_cost(&m_fi, leaf_fi).is_none());

        let (mut m_e, leaf_e, _) = build_leaf(false, false)?;
        let body = m_e.funcs.get(leaf_e).unwrap().body;
        m_e.regions.get_mut(body).unwrap().results.clear();
        assert!(leaf_inline_cost(&m_e, leaf_e).is_none());
        Ok(())
    }

    #[test]
    fn inline_leaf_covers_arity_mismatch_invalid_regions_and_rollback() -> TRes {
        let (mut m, lf, _) = build_leaf(false, false)?;
        assert_eq!(collect_func_regions(&m, RegionId(999)), vec![RegionId(999)]);
        let lb = m.funcs.get(lf).unwrap().body;
        let saved = std::mem::take(&mut m.regions.get_mut(lb).unwrap().params);
        assert_eq!(inline_small_leaf_calls(&mut m).calls_inlined, 0);
        m.regions.get_mut(lb).unwrap().params = saved;
        m.regions.get_mut(lb).unwrap().results[0] = ValueId(9999);
        assert_eq!(inline_small_leaf_calls(&mut m).calls_inlined, 0);

        let mut intr = Interner::new();
        let mut b = ModuleBuilder::new();
        let (lf2, lr, lpv) = b.begin_function(intr.intern("lf"), &[ps()], false, sp())?;
        let mut v = lpv[0];
        for _ in 0..10 {
            let (_, o) = b.emit_const(lr, ConstVal::Int(Int::from(1)), fi(), sp())?;
            v = b.emit_prim(lr, PrimOp::Add, &[v, o], fi(), sp())?.1;
        }
        b.set_region_results(lr, &[v])?;
        let (mf, mr, mpv) = b.begin_function(intr.intern("m"), &[ps()], true, sp())?;
        let mut mv = mpv[0];
        for _ in 0..30 {
            mv = b
                .emit_apply(mr, ApplyTarget::Direct(lf2), &[mv], &[fi()], sp())?
                .1[0];
        }
        b.set_region_results(mr, &[mv])?;
        b.set_entry(mf);
        let rep = inline_small_leaf_calls(&mut b.finish());
        assert!(rep.calls_inlined > 0 && rep.calls_inlined <= 30);
        Ok(())
    }
}
