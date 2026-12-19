//! Pre-lowering IR tree-shaking, handle-remapping, and module-prep (`design/05-04 §1.6`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    AliasClass, ApplyTarget, ContifyDecision, ContifyPlan, ContifyStats, FuncId, ModuleRcPlan,
    NodeId, NodeKind, RegionId, ShareRoots, TreeShakeRoots, TreeShakeStats, ZirModule,
    analyze_contification, apply_alias_facts, compute_reachable_funcs, contify_module_in_place,
    plan_module_rc, tree_shake_module, verify_rc_balance,
};

use crate::{
    CodegenError, abi_map::ValRepr, intrinsics_emit::TierVariantIndex,
    intrinsics_emit::is_pure_native_scalar_intrinsic_apply, proof_fold::domain_i128_bounds,
    proof_opts::ModuleOptPlan, ssa_lower_fuel::FuelLimits, ssa_vec_backends::BackendKernelBundle,
    tail_call::FuncTailPlan,
};

pub(crate) type NativeIntrinsicCtx<'a> = (
    &'a ModuleOptPlan,
    &'a dyn cranelift_codegen::isa::TargetIsa,
    &'a TierVariantIndex,
    Option<FuncId>,
);
const MAX_BOUNDED_ACYCLIC_DEPTH: usize = 16;
type Ctx<'a> = NativeIntrinsicCtx<'a>;
type FuncRemap<'a> = &'a [Option<FuncId>];
type M = ZirModule;
type Rc = ModuleRcPlan;
type Tp = FuncTailPlan;

pub(crate) fn region_has_non_tail_calls(z: &M, c: Ctx<'_>, r: RegionId, tp: &Tp) -> bool {
    has_ntc(z, Some(c), r, tp, None)
}
pub(crate) fn region_has_non_tail_calls_with_leaves(
    z: &M,
    c: Ctx<'_>,
    r: RegionId,
    tp: &Tp,
    lf: &[bool],
) -> bool {
    has_ntc(z, Some(c), r, tp, Some(lf))
}
#[cfg(test)]
pub(crate) fn region_has_non_tail_calls_unopt(z: &M, r: RegionId, tp: &Tp) -> bool {
    has_ntc(z, None, r, tp, None)
}

fn walk_non_tail_applies(
    z: &M,
    ctx: Option<Ctx<'_>>,
    root: RegionId,
    tp: &Tp,
    mut on_call: impl FnMut(NodeId, Option<FuncId>) -> bool,
) -> bool {
    let opt = ctx.map(|c| c.0);
    let (mut st, mut seen) = (vec![root], zed_hash::FastHashSet::default());
    while let Some(rid) = st.pop() {
        if !seen.insert(rid) {
            continue;
        }
        for &nid in z.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let nopt = opt.map(|o| o.node(nid)).unwrap_or_default();
            let Some(node) = (!nopt.is_dead && !tp.is_any_tail_apply(nid))
                .then(|| z.nodes.get(nid))
                .flatten()
            else {
                continue;
            };
            match node.kind {
                NodeKind::Apply { target } => {
                    let d = match target {
                        ApplyTarget::Direct(c) => Some(c),
                        ApplyTarget::Indirect => None,
                    };
                    if on_call(nid, d) {
                        return true;
                    }
                }
                NodeKind::Gamma { branches } => match z.gamma_branches(branches) {
                    Some(brs) => {
                        let ch = nopt.static_gamma_branch.and_then(|c| brs.get(c));
                        st.extend_from_slice(ch.map_or(brs, std::slice::from_ref));
                    }
                    None if on_call(nid, None) => return true,
                    None => {}
                },
                kind => crate::ssa_lower_frame::push_child_regions(z, kind, &mut st),
            }
        }
    }
    false
}

fn has_ntc(z: &M, ctx: Option<Ctx<'_>>, r: RegionId, tp: &Tp, lf: Option<&[bool]>) -> bool {
    walk_non_tail_applies(z, ctx, r, tp, |nid, direct| {
        !direct.is_some_and(|c| {
            lf.is_some_and(|l| l.get(c.index()).copied().unwrap_or(false))
                || ctx.is_some_and(|(o, isa, ti, cf)| {
                    is_pure_native_scalar_intrinsic_apply(z, o, isa, ti, cf, nid, c)
                })
        })
    })
}

/// Iterative `O(V + E)` Tarjan SCC + bounded acyclic call-depth stack-guard analysis.
pub(crate) fn compute_func_stack_guards_and_leaves(
    z: &M,
    rc: &Rc,
    tb: &crate::tail_call::tail_borrow::TailBorrowPlan,
    reg_calls: Option<&[bool]>,
) -> (Vec<bool>, Vec<bool>) {
    let rest = crate::ssa_restitute::collect_needed_restitute_funcs(z, rc);
    let n = z.funcs.len();
    let (mut cg, mut unk) = (vec![Vec::new(); n], vec![false; n]);
    for (fid, fdef) in z.funcs.iter_enumerated() {
        let fi = fid.index();
        if rest.contains(&fid) {
            unk[fi] = true;
            continue;
        }
        if !reg_calls.is_none_or(|m| m.get(fdef.body.index()).copied().unwrap_or(true)) {
            continue;
        }
        let _ = tb;
        let tp = crate::tail_call::analyze_func_self_tail_calls_unopt(z, rc, fid, fdef.body);
        walk_non_tail_applies(z, None, fdef.body, &tp, |_, d| {
            match d {
                Some(c) if c.index() < n => cg[fi].push(c.index()),
                _ => unk[fi] = true,
            }
            false
        });
        cg[fi].sort_unstable();
        cg[fi].dedup();
    }
    tarjan_scc_stack_guards(&cg, &unk)
}

fn eval_scc(comp: &[usize], cg: &[Vec<usize>], unk: &[bool], g: &mut [bool], dep: &mut [usize]) {
    let (mut bad, mut edge, mut mc) = (comp.len() > 1, false, 0usize);
    for &w in comp {
        bad |= unk[w] || cg[w].binary_search(&w).is_ok();
        for &c in &cg[w] {
            (edge, bad, mc) = (true, bad | g[c], mc.max(dep[c]));
        }
    }
    let d = usize::from(edge) * mc.saturating_add(1);
    bad |= d > MAX_BOUNDED_ACYCLIC_DEPTH;
    for &w in comp {
        (g[w], dep[w]) = (bad, if bad { usize::MAX } else { d });
    }
}

fn tarjan_scc_stack_guards(cg: &[Vec<usize>], unk: &[bool]) -> (Vec<bool>, Vec<bool>) {
    let n = cg.len();
    let (mut idx, mut low, mut on_st) = (vec![u32::MAX; n], vec![0u32; n], vec![false; n]);
    let (mut g, mut dep) = (vec![false; n], vec![0usize; n]);
    let (mut scc_st, mut frames, mut comp, mut next) = (Vec::new(), Vec::new(), Vec::new(), 0u32);
    for start in 0..n {
        if idx[start] != u32::MAX {
            continue;
        }
        frames.push((start, 0usize));
        while let Some((u, ei)) = frames.last_mut() {
            let u = *u;
            if *ei == 0 && idx[u] == u32::MAX {
                (idx[u], low[u], on_st[u], next) = (next, next, true, next.saturating_add(1));
                scc_st.push(u);
            }
            if *ei < cg[u].len() {
                let v = cg[u][*ei];
                *ei += 1;
                if idx[v] == u32::MAX {
                    frames.push((v, 0));
                } else if on_st[v] {
                    low[u] = low[u].min(idx[v]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(p, _)) = frames.last() {
                low[p] = low[p].min(low[u]);
            }
            if low[u] != idx[u] {
                continue;
            }
            comp.clear();
            while let Some(w) = scc_st.pop() {
                (on_st[w], _) = (false, comp.push(w));
                if w == u {
                    break;
                }
            }
            eval_scc(&comp, cg, unk, &mut g, &mut dep);
        }
    }
    let safe = (0..n)
        .map(|i| !g[i] && dep[i] < MAX_BOUNDED_ACYCLIC_DEPTH)
        .collect();
    (g, safe)
}

pub(crate) enum PreparedModule<'a> {
    Borrowed {
        zir: &'a M,
        rc: &'a Rc,
        contify_stats: ContifyStats,
    },
    Owned {
        owned: Box<(M, Rc)>,
        contify_stats: ContifyStats,
        per_func_contified: Vec<usize>,
        shake_remap: Option<Vec<Option<FuncId>>>,
    },
}
impl PreparedModule<'_> {
    pub(crate) fn zir(&self) -> &M {
        match self {
            Self::Borrowed { zir, .. } => zir,
            Self::Owned { owned, .. } => &owned.0,
        }
    }
    pub(crate) fn rc(&self) -> &Rc {
        match self {
            Self::Borrowed { rc, .. } => rc,
            Self::Owned { owned, .. } => &owned.1,
        }
    }
    pub(crate) const fn contify_stats(&self) -> ContifyStats {
        match self {
            Self::Borrowed { contify_stats, .. } | Self::Owned { contify_stats, .. } => {
                *contify_stats
            }
        }
    }
    pub(crate) fn shake_remap(&self) -> Option<FuncRemap<'_>> {
        match self {
            Self::Borrowed { .. } => None,
            Self::Owned { shake_remap, .. } => shake_remap.as_deref(),
        }
    }
    pub(crate) fn contified_for_func(&self, fid: FuncId) -> usize {
        match self {
            Self::Borrowed { .. } => 0,
            Self::Owned {
                per_func_contified, ..
            } => per_func_contified.get(fid.0 as usize).copied().unwrap_or(0),
        }
    }
}

pub(crate) fn count_contified_per_func(z: &M, plan: &ContifyPlan) -> Vec<usize> {
    let mut counts = vec![0usize; z.funcs.len()];
    for (fid, fdef) in z.funcs.iter_enumerated() {
        let (mut st, mut seen, mut c) = (vec![fdef.body], zed_hash::FastHashSet::default(), 0usize);
        while let Some(rid) = st.pop() {
            if !seen.insert(rid) {
                continue;
            }
            for &nid in z.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                c += usize::from(
                    plan.decision(nid)
                        .is_some_and(ContifyDecision::is_contified),
                );
                if let Some(n) = z.nodes.get(nid) {
                    crate::ssa_lower_frame::push_child_regions(z, n.kind, &mut st);
                    if let NodeKind::Lambda { body, .. } = n.kind {
                        st.push(body);
                    }
                }
            }
        }
        counts[fid.0 as usize] = c;
    }
    counts
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ParamExpectation {
    pub(crate) repr: ValRepr,
    pub(crate) bounds: Option<(i128, i128)>,
    pub(crate) require_heap: bool,
}

#[must_use]
pub(crate) fn build_param_expectations(
    z: &M,
    o: &ModuleOptPlan,
    body: RegionId,
) -> Vec<ParamExpectation> {
    let ps = z.regions.get(body).map_or(&[][..], |r| &r.params);
    ps.iter()
        .map(|&p| {
            let repr = o.repr(p);
            let bounds = (repr == ValRepr::UnboxedI64)
                .then(|| z.edge_fact(p)?.domain.as_ref().and_then(domain_i128_bounds))
                .flatten();
            let require_heap = repr == ValRepr::BoxedWord
                && crate::ssa_flat_else::is_guaranteed_heap_array(o, z, p);
            ParamExpectation {
                repr,
                bounds,
                require_heap,
            }
        })
        .collect()
}
#[must_use]
pub(crate) fn share_roots_has_raw_ids(r: &ShareRoots) -> bool {
    !r.parallel_regions.is_empty() || !r.parallel_nodes.is_empty() || !r.shared_values.is_empty()
}
#[must_use]
pub(crate) fn remap_share_roots(r: &ShareRoots, rm: FuncRemap<'_>) -> ShareRoots {
    let pf = r
        .parallel_funcs
        .iter()
        .filter_map(|f| rm.get(f.index()).copied()?)
        .collect();
    ShareRoots {
        parallel_funcs: pf,
        exported_may_run_parallel: r.exported_may_run_parallel,
        ports_share_values: r.ports_share_values,
        ..ShareRoots::new()
    }
}
#[must_use]
pub(crate) fn remap_jit_overrides(
    rm: Option<FuncRemap<'_>>,
    fl: Option<&FuelLimits>,
    sh: Option<&ShareRoots>,
) -> (Option<FuelLimits>, Option<ShareRoots>) {
    let Some(rm) = rm else { return (None, None) };
    (
        fl.filter(|f| !f.is_empty()).map(|f| f.remap(rm)),
        sh.map(|s| remap_share_roots(s, rm)),
    )
}
#[must_use]
pub(crate) fn remap_backend_bundle_opt(
    rm: Option<FuncRemap<'_>>,
    bs: Option<&BackendKernelBundle>,
) -> Option<BackendKernelBundle> {
    let (rm, b) = (rm?, bs?);
    (!b.polymorphic_funcs.is_empty()).then(|| {
        let mut out = b.clone();
        let pf = &b.polymorphic_funcs;
        out.polymorphic_funcs = pf
            .iter()
            .filter_map(|f| rm.get(f.index()).copied()?)
            .collect();
        out
    })
}

pub(crate) struct PreparedCodegen<'a> {
    pub(crate) prepared: PreparedModule<'a>,
    widened: Option<M>,
    fuel: Option<FuelLimits>,
    share: Option<ShareRoots>,
}
impl<'a> PreparedCodegen<'a> {
    pub(crate) fn zir(&self) -> &M {
        self.widened.as_ref().unwrap_or_else(|| self.prepared.zir())
    }
    pub(crate) fn rc(&self) -> &Rc {
        self.prepared.rc()
    }
    pub(crate) fn fuel<'b>(&'b self, raw: Option<&'b FuelLimits>) -> Option<&'b FuelLimits> {
        self.fuel.as_ref().or(raw)
    }
    pub(crate) fn share<'b>(&'b self, raw: Option<&'b ShareRoots>) -> Option<&'b ShareRoots> {
        self.share.as_ref().or(raw)
    }
}
pub(crate) fn prepare_module_with_overrides<'a>(
    z: &'a M,
    rc: &'a Rc,
    sh: Option<&ShareRoots>,
    fl: Option<&FuelLimits>,
    atom: u32,
) -> Result<PreparedCodegen<'a>, CodegenError> {
    let allow = !sh.is_some_and(share_roots_has_raw_ids);
    let prepared = crate::tail_call::prepare_module_for_codegen_opts(z, rc, allow)?;
    let (fuel, share) = remap_jit_overrides(prepared.shake_remap(), fl, sh);
    let widened = fuel
        .as_ref()
        .or(fl)
        .filter(|f| !f.is_empty())
        .map(|f| crate::ssa_lower_fuel::widen_zir_for_fuel(prepared.zir(), f, atom));
    Ok(PreparedCodegen {
        prepared,
        widened,
        fuel,
        share,
    })
}
#[must_use]
pub(crate) fn invert_func_remap(rm: FuncRemap<'_>, new_len: usize) -> Vec<FuncId> {
    let mut inv = vec![FuncId(0); new_len];
    for (i, slot) in rm.iter().enumerate() {
        if let Some(nf) = *slot
            && nf.index() < new_len
        {
            inv[nf.index()] = FuncId(u32::try_from(i).unwrap_or(u32::MAX));
        }
    }
    inv
}
pub(crate) fn plan_apply_verify_rc(m: &mut M) -> Result<Rc, CodegenError> {
    let rc = plan_module_rc(m)?;
    apply_alias_facts(m, &rc);
    verify_rc_balance(m, &rc)?;
    Ok(rc)
}
pub(crate) fn defensive_shake_if_needed(
    z: &M,
) -> Result<Option<(M, Rc, TreeShakeStats)>, CodegenError> {
    let roots = z.entry.is_some() || z.funcs.iter_enumerated().any(|(_, f)| f.exported);
    let mode = &TreeShakeRoots::EntryAndExported;
    if !roots || compute_reachable_funcs(z, mode)?.iter().all(|&l| l) {
        return Ok(None);
    }
    let (mut shaken, stats) = tree_shake_module(z, mode)?;
    shaken
        .edge_facts
        .iter_mut()
        .for_each(|f| f.alias = AliasClass::Unknown);
    let rc = plan_apply_verify_rc(&mut shaken)?;
    Ok(Some((shaken, rc, stats)))
}
pub(crate) fn run_prepare_module<'a>(
    z: &'a M,
    rc: &'a Rc,
    allow: bool,
) -> Result<PreparedModule<'a>, CodegenError> {
    let sh = allow
        .then(|| defensive_shake_if_needed(z))
        .transpose()?
        .flatten();
    let (mut az, mut arc, mut shake_remap) = sh.map_or((None, None, None), |(sz, src, st)| {
        (Some(sz), Some(src), Some(st.func_remap))
    });
    crate::leaf_inline::maybe_inline_leaf_calls(allow, z, &mut az, &mut arc)?;
    if allow
        && let Some((sz, src, st)) = az
            .as_ref()
            .map(defensive_shake_if_needed)
            .transpose()?
            .flatten()
    {
        let next = st.func_remap;
        shake_remap = Some(shake_remap.map_or_else(
            || next.clone(),
            |prev| {
                prev.into_iter()
                    .map(|s| s.and_then(|f| next.get(f.index()).copied().flatten()))
                    .collect()
            },
        ));
        (az, arc) = (Some(sz), Some(src));
    }
    let cur = az.as_ref().unwrap_or(z);
    let has_lam = cur
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Lambda { .. }));
    let plan = has_lam.then(|| analyze_contification(cur)).transpose()?;
    let (owned, contify_stats, per_func_contified) =
        if let Some(p) = plan.as_ref().filter(|p| p.contifiable_count() > 0) {
            let pfc = count_contified_per_func(cur, p);
            let mut owned = az.unwrap_or_else(|| z.clone());
            let stats = contify_module_in_place(&mut owned)?;
            let rc_plan = plan_apply_verify_rc(&mut owned)?;
            (Box::new((owned, rc_plan)), stats, pfc)
        } else {
            let stats = plan
                .as_ref()
                .map_or_else(ContifyStats::default, ContifyPlan::stats);
            let Some((sz, src)) = az.zip(arc) else {
                return Ok(PreparedModule::Borrowed {
                    zir: z,
                    rc,
                    contify_stats: stats,
                });
            };
            (Box::new((sz, src)), stats, Vec::new())
        };
    Ok(PreparedModule::Owned {
        owned,
        contify_stats,
        per_func_contified,
        shake_remap,
    })
}
