//! Naive recursion -> bottom-up affine-wavefront DP lowering (`Wave O22A`).
//!
//! Rewrites pure top-level functions whose `>= 2` direct self-calls shift
//! `d >= 1` integer recursion indices by constant affine offsets (invariant
//! parameters forwarded unchanged) into loops, fail-closed:
//!
//! - **Mode 1** (`d == 1`, linear constant-coefficient, `L <= 4`): exact
//!   `O(L^3 log n)` companion-matrix squaring (`lower_matrix`).
//! - **Mode 2** (`d == 1`, general, `L <= 8`): `O(n)`-time `L`-register rolling
//!   `Theta` (`lower_1d`).
//! - **Mode 3** (`d >= 2`): lexicographic nested `Theta` over the reachable box
//!   with an outer-axis slab ring and a certified `d`-dimensional
//!   `ThetaWavefrontSpec` (`lower_nd`).
//!
//! The dependence cone is certified by [`affine_wf`] (primitive separating
//! normal + unimodular non-negative shear). Base-case anchors are proven by an
//! exact decision procedure over guard atoms (`guard`); inputs outside the
//! anchored domain take either a provable base path or the original recursion
//! (exact semantics for every input, including negative coordinates).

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
use zed_intern::Interner;
use zed_zir::{
    EdgeFact, FuncId, ModuleBuilder, PrimOp, RegionId, RegionKind, ValueId, ZirError, ZirModule,
    validate_module,
};

pub use affine_wf::{
    AffineWavefrontError, AffineWavefrontShape, solve_affine_wavefront,
    verify_affine_wavefront_shape,
};

use self::analyze::{DpMode, ElseKind, RecDpPlan, Reject, analyze_func};
use self::emit::{CallImpl, Em, clone_body, dummy_value};
use crate::OptError;
use crate::contify_scc_clone::{get_region, region_param_specs, sanitize_fact};
use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

/// Mode switches for [`rec_dp_module`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecDpConfig {
    /// Lower linear `d == 1` recurrences through matrix squaring.
    pub enable_matrix: bool,
    /// Lower general `d == 1` recurrences through rolling registers.
    pub enable_rolling: bool,
    /// Lower `d >= 2` recurrences through the slab-ring wavefront nest.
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
    /// Functions rewritten into loops.
    pub funcs_lowered: usize,
    /// Mode 1 matrix-squaring rewrites.
    pub matrix_lowered: usize,
    /// Mode 2 rolling-register rewrites.
    pub rolling_lowered: usize,
    /// Mode 3 `d >= 2` wavefront rewrites.
    pub wavefront_lowered: usize,
    /// Certified `ThetaLoopPlan`s attached (wavefront plans carry a `ThetaWavefrontSpec`).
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

/// Rewrites every eligible naive recursive function in `module` into a
/// bottom-up DP loop, validating the result; leaves `module` unchanged on error.
///
/// # Errors
/// Returns [`RecDpError`] when lowering, compaction, or validation fails.
pub fn rec_dp_module(
    module: &mut ZirModule,
    interner: &Interner,
    cfg: &RecDpConfig,
) -> Result<RecDpStats, RecDpError> {
    let mut stats = RecDpStats::default();
    let special = special_func_mask(module);
    let mut plans = Vec::new();
    for (fid, _) in module.funcs.iter_enumerated() {
        stats.funcs_considered += 1;
        match analyze_func(module, fid, &special) {
            Ok(plan) if mode_enabled(cfg, &plan.mode) => plans.push(plan),
            Ok(_) => stats.rejected_config += 1,
            Err(r) => stats.record(r),
        }
    }
    if plans.is_empty() {
        return Ok(stats);
    }
    let src = module.clone();
    match lower_all(&src, std::mem::take(module), &plans, interner, &mut stats) {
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
    plans: &[RecDpPlan],
    interner: &Interner,
    stats: &mut RecDpStats,
) -> Result<ZirModule, RecDpError> {
    let mut b = ModuleBuilder::from_existing(base);
    let mut bodies = Vec::with_capacity(plans.len());
    for plan in plans {
        bodies.push((plan.func, lower_plan(src, &mut b, plan, interner, stats)?));
    }
    let mut out = b.finish();
    for (fid, body) in bodies {
        out.funcs.get_mut(fid).ok_or(RecDpError::Malformed)?.body = body;
    }
    let mut batch = RewriteBatch::new(&out, 0);
    let compacted = compact_module(&mut out, &mut batch)?;
    validate_module(&compacted)?;
    Ok(compacted)
}

/// Emits the replacement body `Gamma(in_domain(p), [else_path, dp_path])`.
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
    let out_fact: EdgeFact = sanitize_fact(Some(&plan.result_fact));
    let outs = em.gamma(body, ok, &[], &[else_r, dp_r], &[out_fact], span);
    em.set_results(body, &outs);
    let body = em.finish(body)?;
    stats.plans_attached += usize::from(attached);
    stats.funcs_lowered += 1;
    Ok(body)
}

/// `p` lies on the anchored side of every axis (matrix mode: `p_0 >= n0`).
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
        let Some(a) = dp.anchor else {
            continue;
        };
        let av = em.int(r, a);
        let op = if dp.sigma > 0 { PrimOp::Ge } else { PrimOp::Le };
        let test = em.cmp(r, op, p[axis], av);
        acc = Some(match acc {
            Some(x) => em.and(r, x, test),
            None => test,
        });
    }
    match acc {
        Some(v) => v,
        None => em.bool_const(r, true),
    }
}

/// Marks functions whose bodies must never be rewritten (tags and boundaries).
pub(crate) fn special_func_mask(module: &ZirModule) -> Vec<bool> {
    let n = module.funcs.len();
    let mut special = vec![false; n];
    let mut mark = |fid: FuncId| {
        if let Some(slot) = special.get_mut(fid.index()) {
            *slot = true;
        }
    };
    module.cryptosafe_funcs.iter().for_each(|&f| mark(f));
    module.memoized_funcs.iter().for_each(|&f| mark(f));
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
