//! Naive recursion -> bottom-up affine-wavefront DP lowering (`Wave O22A`)
//! and declarative 2D `Ring2` `O(min(m, n))` ring-buffer reuse.

#![forbid(unsafe_code)]

pub mod affine_wf;

mod affine_solve;
mod analyze;
mod analyze_domain;
#[cfg(test)]
mod cov_a_tests;
#[cfg(test)]
mod cov_b_tests;
#[cfg(test)]
mod cov_c_tests;
#[cfg(test)]
mod cov_d_tests;
mod emit;
mod guard;
mod lower_1d;
mod lower_matrix;
mod lower_nd;
#[cfg(test)]
mod lower_tests;
#[cfg(test)]
mod reject_tests;
#[cfg(test)]
mod tests;

use thiserror::Error;
use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_zir::{
    FuncId, ModuleBuilder, NodeId, NodeKind, PrimOp, Purity, RegionId, RegionKind, ValueId,
    ZirError, ZirModule, validate_module,
};

pub use affine_wf::{
    AffineWavefrontError, AffineWavefrontShape, solve_affine_wavefront,
    verify_affine_wavefront_shape,
};

use self::affine_wf::ring2_types::Ring2Plan;
use self::analyze::{DpMode, ElseKind, RecDpPlan, Reject, analyze_func};
use self::emit::{CallImpl, Em, clone_body, dummy_value};
use self::lower_1d::analyze_ring2_plans;
use self::lower_matrix::lower_ring2_plan;
use crate::OptError;
use crate::contify_scc_clone::{
    direct_child_regions, get_region, region_param_specs, sanitize_fact,
};
use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

/// Mode switches for [`rec_dp_module`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecDpConfig {
    /// Lower linear `d == 1` recurrences through matrix squaring.
    pub enable_matrix: bool,
    /// Lower general `d == 1` recurrences through rolling registers.
    pub enable_rolling: bool,
    /// Lower `d >= 2` recurrences and declarative 2D `Ring2` families through `O(min(m, n))` rings.
    pub enable_wavefront: bool,
}

impl Default for RecDpConfig {
    fn default() -> Self {
        Self {
            enable_matrix: true,
            enable_rolling: true,
            enable_wavefront: true,
        }
    }
}

/// Counters returned by [`rec_dp_module`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RecDpStats {
    /// Functions analyzed.
    pub funcs_considered: usize,
    /// Functions or declarative 2D `Ring2` families rewritten.
    pub funcs_lowered: usize,
    /// Mode 1 matrix-squaring rewrites.
    pub matrix_lowered: usize,
    /// Mode 2 rolling-register rewrites.
    pub rolling_lowered: usize,
    /// Mode 3 `d >= 2` wavefront and declarative 2D `Ring2` rewrites.
    pub wavefront_lowered: usize,
    /// Certified `ThetaLoopPlan`s attached.
    pub plans_attached: usize,
    /// Rewrites keeping an exact original-recursion fallback for out-of-domain inputs.
    pub fallback_guards: usize,
    /// Tagged / boundary functions skipped.
    pub rejected_special: usize,
    /// Functions with disallowed nodes or non-`int` single results.
    pub rejected_shape: usize,
    /// Functions with fewer than two direct self-calls.
    pub rejected_not_recursive: usize,
    /// Non-affine, non-constant, or permuted recursion arguments.
    pub rejected_params: usize,
    /// Zero / oversized dependences or cyclic dependence cones.
    pub rejected_deps: usize,
    /// Base cases not provably bounding the dependence region.
    pub rejected_domain: usize,
    /// Plans disabled by [`RecDpConfig`].
    pub rejected_config: usize,
}

impl RecDpStats {
    fn record(&mut self, r: Reject) {
        match r {
            Reject::Special => self.rejected_special += 1,
            Reject::Shape | Reject::Impure => self.rejected_shape += 1,
            Reject::NotRecursive => self.rejected_not_recursive += 1,
            Reject::Params => self.rejected_params += 1,
            Reject::Deps | Reject::Cyclic => self.rejected_deps += 1,
            Reject::Domain => self.rejected_domain += 1,
        }
    }
}

/// Errors returned by [`rec_dp_module`] (the input module is left unchanged).
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RecDpError {
    /// Lowered ZIR failed structural validation or construction.
    #[error("invalid ZIR in rec_dp: {0}")]
    InvalidZir(#[from] ZirError),
    /// Compaction of the rewritten module failed.
    #[error("rec_dp compaction failed: {0}")]
    Compact(#[from] OptError),
    /// A planned body violated a lowering invariant.
    #[error("rec_dp lowering hit a malformed body")]
    Malformed,
}

/// Rewrites every eligible naive recursive function and corner-only declarative 2D
/// `Ring2` DP family in `module` into `O(min(m, n))`-storage loops, validating the
/// result; leaves `module` unchanged on error.
pub fn rec_dp_module(
    module: &mut ZirModule,
    interner: &Interner,
    cfg: &RecDpConfig,
) -> Result<RecDpStats, RecDpError> {
    let mut stats = RecDpStats::default();
    let mut special = special_func_mask(module);
    let mut plans = Vec::new();
    for (fid, _) in module.funcs.iter_enumerated() {
        stats.funcs_considered += 1;
        match analyze_func(module, fid, &special) {
            Ok(plan) if mode_enabled(cfg, &plan.mode) => {
                special[fid.index()] = true;
                plans.push(plan);
            }
            Ok(_) => stats.rejected_config += 1,
            Err(r) => stats.record(r),
        }
    }
    let ring2 = if cfg.enable_wavefront {
        analyze_ring2_plans(module, &special)
    } else {
        Vec::new()
    };
    if plans.is_empty() && ring2.is_empty() {
        return Ok(stats);
    }
    let src = module.clone();
    match lower_all(
        &src,
        std::mem::take(module),
        (&plans, &ring2),
        interner,
        &mut stats,
    ) {
        Ok(out) => {
            *module = out;
            Ok(stats)
        }
        Err(e) => {
            *module = src;
            Err(e)
        }
    }
}

const fn mode_enabled(cfg: &RecDpConfig, mode: &DpMode) -> bool {
    match mode {
        DpMode::Matrix(_) => cfg.enable_matrix,
        DpMode::Rolling => cfg.enable_rolling,
        DpMode::Slab => cfg.enable_wavefront,
    }
}

fn lower_all(
    src: &ZirModule,
    base: ZirModule,
    (plans, ring2): (&[RecDpPlan], &[Ring2Plan]),
    interner: &Interner,
    stats: &mut RecDpStats,
) -> Result<ZirModule, RecDpError> {
    let mut b = ModuleBuilder::from_existing(base);
    let mut bodies = Vec::with_capacity(plans.len());
    for plan in plans {
        bodies.push((plan.func, lower_plan(src, &mut b, plan, interner, stats)?));
    }
    let mut patches = Vec::with_capacity(ring2.len());
    for rplan in ring2 {
        patches.push(lower_ring2_plan(src, &mut b, rplan, interner)?);
    }
    let mut out = b.finish();
    for (fid, body) in bodies {
        out.funcs.get_mut(fid).ok_or(RecDpError::Malformed)?.body = body;
    }
    for patch in &patches {
        for &(rid, orig_len) in &patch.touched_regions {
            if let Some(reg) = out.regions.get_mut(rid) {
                reg.nodes.truncate(orig_len);
            }
        }
    }
    let mut batch = RewriteBatch::new(&out, 0);
    for patch in patches {
        for (rid, anchor, new_nid) in patch.insertions {
            batch.insert_before(rid, anchor, new_nid);
        }
        for dead in patch.dead_nids {
            batch.dead_nodes[dead.index()] = true;
        }
        for (old_v, new_v) in patch.substs {
            batch.subst[old_v.index()] = Some(new_v);
        }
        stats.funcs_lowered += 1;
        stats.wavefront_lowered += 1;
        stats.plans_attached += usize::from(patch.plan_attached);
    }
    let compacted = compact_module(&mut out, &mut batch)?;
    validate_module(&compacted)?;
    Ok(compacted)
}

pub(super) fn lower_plan(
    src: &ZirModule,
    b: &mut ModuleBuilder,
    plan: &RecDpPlan,
    interner: &Interner,
    stats: &mut RecDpStats,
) -> Result<RegionId, RecDpError> {
    let span = src.funcs.get(plan.func).ok_or(RecDpError::Malformed)?.span;
    let specs = region_param_specs(src, &get_region(src, plan.body)?.params);
    let mut em = Em::new(b, span);
    let (body, fparams) = em.region_specs(RegionKind::Function, &specs);
    let mut p = Vec::with_capacity(plan.dims.len());
    for d in &plan.dims {
        let Some(&pv) = fparams.get(d.param) else {
            em.fail();
            return em.finish(body);
        };
        p.push(pv);
    }
    let ok = emit_in_domain(&mut em, body, plan, &p);
    let (else_r, _) = em.region(RegionKind::GammaBranch, &[]);
    let else_impl = match plan.else_kind {
        ElseKind::BaseDirect => CallImpl::Dummy(dummy_value(plan)),
        ElseKind::Fallback => CallImpl::Recurse,
    };
    stats.fallback_guards += usize::from(plan.else_kind == ElseKind::Fallback);
    let else_v = clone_body(src, &mut em, plan, else_r, &fparams, &else_impl);
    em.set_results(else_r, &[else_v]);
    let (dp_r, _) = em.region(RegionKind::GammaBranch, &[]);
    let at = (dp_r, fparams.as_slice(), p.as_slice());
    let (dp_v, attached) = match &plan.mode {
        DpMode::Matrix(m) => {
            stats.matrix_lowered += 1;
            (lower_matrix::lower_matrix(src, &mut em, plan, m, at), false)
        }
        DpMode::Rolling => {
            stats.rolling_lowered += 1;
            lower_1d::lower_rolling(src, &mut em, plan, at, interner)
        }
        DpMode::Slab => {
            stats.wavefront_lowered += 1;
            lower_nd::lower_slab(src, &mut em, plan, at, interner)
        }
    };
    em.set_results(dp_r, &[dp_v]);
    let outs = em.gamma(
        body,
        ok,
        &[],
        &[else_r, dp_r],
        &[sanitize_fact(Some(&plan.result_fact))],
        span,
    );
    em.set_results(body, &outs);
    let body = em.finish(body)?;
    stats.plans_attached += usize::from(attached);
    stats.funcs_lowered += 1;
    Ok(body)
}

pub(super) fn emit_in_domain(
    em: &mut Em<'_>,
    r: RegionId,
    plan: &RecDpPlan,
    p: &[ValueId],
) -> ValueId {
    if p.len() < plan.dims.len() {
        em.fail();
        return ValueId(0);
    }
    if let DpMode::Matrix(m) = &plan.mode {
        let Some(&p0) = p.first() else {
            em.fail();
            return ValueId(0);
        };
        let n0 = em.int(r, m.n0);
        return em.cmp(r, PrimOp::Ge, p0, n0);
    }
    let mut acc: Option<ValueId> = None;
    for (axis, dp) in plan.dims.iter().enumerate() {
        let Some(a) = dp.anchor else { continue };
        let av = em.int(r, a);
        let op = if dp.sigma > 0 { PrimOp::Ge } else { PrimOp::Le };
        let test = em.cmp(r, op, p[axis], av);
        acc = Some(acc.map_or(test, |x| em.and(r, x, test)));
    }
    acc.unwrap_or_else(|| em.bool_const(r, true))
}

pub(crate) fn special_func_mask(module: &ZirModule) -> Vec<bool> {
    let mut special = vec![false; module.funcs.len()];
    let mut mark = |fid: FuncId| {
        if let Some(slot) = special.get_mut(fid.index()) {
            *slot = true;
        }
    };
    for &f in module.cryptosafe_funcs.iter().chain(&module.memoized_funcs) {
        mark(f);
    }
    module.intrinsics.iter().for_each(|t| mark(t.func));
    module.c_exports.iter().for_each(|e| mark(e.func));
    module.foreign_imports.iter().for_each(|i| mark(i.func));
    module.linalg_tags.iter().for_each(|t| mark(t.func));
    module.ad_sites.iter().for_each(|s| mark(s.func));
    for tv in &module.tier_variants {
        mark(tv.base_func);
        mark(tv.variant_func);
    }
    special
}

pub(super) fn resolve_alias(aliases: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    for _ in 0..8 {
        match aliases.get(&v) {
            Some(&nxt) if nxt != v => v = nxt,
            _ => break,
        }
    }
    v
}

pub(super) fn collect_tree_regs_and_aliases(
    src: &ZirModule,
    root: RegionId,
    only_gamma: bool,
    regs: &mut FastHashSet<RegionId>,
    aliases: &mut FastHashMap<ValueId, ValueId>,
) {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = regs.insert(rid).then(|| src.regions.get(rid)).flatten() else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            let ins = src.node_inputs(nid).unwrap_or(&[]);
            if let NodeKind::Gamma { branches } = kind {
                for &br in src.gamma_branches(branches).unwrap_or(&[]) {
                    if let Some(breg) = src.regions.get(br) {
                        for (&fi, &bp) in ins.iter().skip(1).zip(&breg.params) {
                            aliases.insert(bp, resolve_alias(aliases, fi));
                        }
                        stack.push(br);
                    }
                }
            } else if !only_gamma {
                stack.extend(direct_child_regions(src, kind));
            }
        }
    }
}

fn is_pure_cloneable_tree(
    src: &ZirModule,
    nid: NodeId,
    ext_vals: &mut Vec<ValueId>,
    local_regs: &FastHashSet<RegionId>,
) -> bool {
    let Some(node) = src.nodes.get(nid) else {
        return false;
    };
    if src
        .node_outputs(nid)
        .unwrap_or(&[])
        .iter()
        .any(|&v| src.edge_fact(v).is_none_or(|f| f.purity != Purity::Pure))
    {
        return false;
    }
    for &inp in src.node_inputs(nid).unwrap_or(&[]) {
        if src
            .values
            .get(inp)
            .is_none_or(|d| !local_regs.contains(&d.region))
        {
            ext_vals.push(inp);
        }
    }
    match node.kind {
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::Apply { .. } => true,
        NodeKind::Gamma { .. } | NodeKind::ElseHandle { .. } => {
            direct_child_regions(src, node.kind).into_iter().all(|cr| {
                src.regions.get(cr).is_some_and(|reg| {
                    reg.nodes
                        .iter()
                        .all(|&cn| is_pure_cloneable_tree(src, cn, ext_vals, local_regs))
                })
            })
        }
        _ => false,
    }
}

pub(super) fn slice_region_for_value(
    src: &ZirModule,
    rid: RegionId,
    roots: &[ValueId],
    stop_vals: &FastHashSet<ValueId>,
    forbid_vals: &[ValueId],
    ext_vals: &mut Vec<ValueId>,
) -> Option<Vec<NodeId>> {
    let reg = src.regions.get(rid)?;
    let mut needed: FastHashSet<ValueId> = roots
        .iter()
        .copied()
        .filter(|v| !stop_vals.contains(v))
        .collect();
    let mut selected = Vec::new();
    for &nid in reg.nodes.iter().rev() {
        if !src
            .node_outputs(nid)
            .unwrap_or(&[])
            .iter()
            .any(|v| needed.contains(v))
        {
            continue;
        }
        let (mut tree_regs, mut dummy_al) = (FastHashSet::default(), FastHashMap::default());
        tree_regs.insert(rid);
        for cr in direct_child_regions(src, src.nodes.get(nid)?.kind) {
            collect_tree_regs_and_aliases(src, cr, false, &mut tree_regs, &mut dummy_al);
        }
        let mut node_ext = Vec::new();
        if !is_pure_cloneable_tree(src, nid, &mut node_ext, &tree_regs) {
            return None;
        }
        for inp in src
            .node_inputs(nid)
            .unwrap_or(&[])
            .iter()
            .copied()
            .chain(node_ext)
        {
            if forbid_vals.contains(&inp) {
                return None;
            }
            if !stop_vals.contains(&inp) {
                if src.values.get(inp).is_some_and(|d| d.region == rid) {
                    needed.insert(inp);
                } else {
                    ext_vals.push(inp);
                }
            }
        }
        selected.push(nid);
    }
    (!forbid_vals.iter().any(|v| needed.contains(v))).then(|| {
        selected.reverse();
        selected
    })
}
