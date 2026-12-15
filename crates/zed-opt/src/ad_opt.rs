//! Reverse-mode AD optimization pass, Griewank–Walther binomial Revolve
//! checkpointing planner & simulator, and higher-order Hessian-vector product
//! (`hvp(f) = jvp(gradient(f))`) composition (`R6-02b/rev-vjp`).
//!
//! All algorithms are strictly iterative (`O(V + E)` for ZIR cleanup/DCE and
//! `O(T log T)` for Revolve schedule generation, zero native recursion).

#![forbid(unsafe_code)]

mod cleanup;
mod cleanup_pred;
#[cfg(test)]
#[path = "../tests/ad_opt_unit_cov/cleanup_pred_tests.rs"]
mod cleanup_pred_tests;
mod rebuild;
mod rebuild_par;
mod revolve;

use thiserror::Error;
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, JvpConfig, JvpError, JvpMathCatalog, JvpMode, JvpStats, PrimOp,
    VjpConfig, VjpError, VjpStats, VjpTapePolicy, ZirError, ZirModule, ZirType, gradient_function,
    jvp_function, validate_module,
};

pub use cleanup::optimize_ad_module;
pub use revolve::{
    MAX_REVOLVE_STEPS, plan_revolve, plan_tape_strategy, revolve_beta, revolve_min_reps,
    revolve_num_forward_steps, simulate_revolve_plan,
};

/// Errors returned by AD optimization, Revolve planning, or HVP composition.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum AdOptError {
    /// Source or transformed ZIR failed structural validation.
    #[error("invalid ZIR in AD optimizer: {0}")]
    InvalidZir(#[from] ZirError),
    /// Reverse-mode VJP / gradient stage failed.
    #[error("reverse-mode gradient failed during HVP composition: {0}")]
    Vjp(#[from] VjpError),
    /// Forward-mode JVP stage failed.
    #[error("forward-mode JVP failed during HVP composition: {0}")]
    Jvp(#[from] JvpError),
    /// Invalid Revolve checkpoint budget (`steps == 0` or `max_slots == 0`).
    #[error(
        "invalid Revolve checkpoint budget: steps={steps}, max_slots={max_slots} (both must be >= 1)"
    )]
    InvalidRevolveBudget {
        /// Requested loop step count.
        steps: usize,
        /// Requested maximum checkpoint slots.
        max_slots: usize,
    },
    /// Revolve schedule failed simulation invariants.
    #[error("invalid Revolve schedule: {0}")]
    InvalidRevolveSchedule(&'static str),
}

/// Configuration for [`optimize_ad_module`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdOptConfig {
    /// Floating-point algebraic law regime (`StrictIeee` default vs `Reals`).
    pub mode: JvpMode,
    /// Fold `TupleGet(i)(TupleMake(..))` projections produced by AD packing.
    pub fold_tuple_projections: bool,
    /// Eliminate dead pure primal/cotangent nodes via backward liveness DCE.
    pub eliminate_dead_nodes: bool,
}

impl AdOptConfig {
    /// Strict IEEE-754 AD cleanup configuration (preserves `-0.0` and `NaN` bit-for-bit).
    #[must_use]
    pub const fn strict_ieee() -> Self {
        Self {
            mode: JvpMode::StrictIeee,
            fold_tuple_projections: true,
            eliminate_dead_nodes: true,
        }
    }

    /// Opt-in `#reals` AD cleanup enabling additive/multiplicative zero folding
    /// on non-atom-union scalar edges.
    #[must_use]
    pub const fn reals() -> Self {
        Self {
            mode: JvpMode::Reals,
            fold_tuple_projections: true,
            eliminate_dead_nodes: true,
        }
    }
}

impl Default for AdOptConfig {
    fn default() -> Self {
        Self::strict_ieee()
    }
}

/// Summary metrics collected by [`optimize_ad_module`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AdOptStats {
    /// Algebraic scalar identities folded (`x * 1`, `x / 1`, `--x`, `#reals` zero laws).
    pub identities_folded: usize,
    /// `TupleGet(i)(TupleMake(..))` projections eliminated.
    pub tuple_projections_folded: usize,
    /// Pure dead primal/cotangent nodes eliminated by backward liveness DCE.
    pub dead_nodes_eliminated: usize,
    /// Node count before optimization.
    pub nodes_before: usize,
    /// Node count after optimization.
    pub nodes_after: usize,
}

/// Output of [`optimize_ad_module`].
#[derive(Clone, Debug)]
pub struct AdOptResult {
    /// Optimized, validated [`ZirModule`] preserving `FuncId` indices 1-to-1.
    pub module: ZirModule,
    /// Optimization pass metrics.
    pub stats: AdOptStats,
}

/// Atomic step in a Griewank–Walther binomial Revolve checkpointing schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RevolveAction {
    /// Save the current primal loop state at `step` into checkpoint slot `slot`.
    TakeCheckpoint {
        /// Zero-based checkpoint slot index (`< max_slots`).
        slot: usize,
        /// Primal time step index saved.
        step: usize,
    },
    /// Advance primal loop execution forward from `from` to `to` (`to > from`) without saving tape.
    Advance {
        /// Starting step index.
        from: usize,
        /// Target step index (`to > from`).
        to: usize,
    },
    /// First reverse turn: run forward+adjoint on the final step `steps - 1`.
    FirstTurn {
        /// Step index differentiated (`steps - 1`).
        step: usize,
    },
    /// Subsequent reverse turn: run forward+adjoint on `step` (strictly decreasing down to `0`).
    YouTurn {
        /// Step index differentiated.
        step: usize,
    },
    /// Restore previously saved primal state `step` from checkpoint slot `slot`.
    Restore {
        /// Checkpoint slot index restored.
        slot: usize,
        /// Expected primal step index held in `slot`.
        step: usize,
    },
}

/// Optimal binomial checkpointing schedule generated by [`plan_revolve`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevolvePlan {
    /// Total loop iterations `T >= 1` reversed.
    pub steps: usize,
    /// Maximum simultaneous checkpoint slots `c >= 1`.
    pub max_slots: usize,
    /// Minimum recomputation tier `r` satisfying `beta(max_slots, r) >= steps`.
    pub optimal_reps: usize,
    /// Theoretical minimum forward-only recomputation steps `p(steps, max_slots)`.
    pub total_forward_steps: usize,
    /// Ordered sequence of Revolve actions executing the reverse sweep.
    pub actions: Vec<RevolveAction>,
}

impl RevolvePlan {
    /// Converts this Revolve plan into a [`VjpTapePolicy::Checkpointed`] for `zed-zir`.
    #[must_use]
    pub const fn to_vjp_tape_policy(&self) -> VjpTapePolicy {
        VjpTapePolicy::Checkpointed {
            max_slots: self.max_slots,
            step_hint: Some(self.steps),
        }
    }
}

/// Verification report returned by [`simulate_revolve_plan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RevolveSimReport {
    /// Number of steps differentiated (`== plan.steps` on a valid schedule).
    pub steps_differentiated: usize,
    /// Total forward-only `Advance` steps executed (`== plan.total_forward_steps`).
    pub forward_steps_executed: usize,
    /// Peak simultaneously occupied checkpoint slots (`<= plan.max_slots`).
    pub peak_live_slots: usize,
    /// `true` iff steps were differentiated in exact reverse order `T-1, T-2, ..., 0`.
    pub exact_reverse_order: bool,
}

/// Tape vs Revolve checkpointing decision returned by [`plan_tape_strategy`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TapeStrategy {
    /// Full linear tape fits inside `tape_budget_bytes` (`O(T)` space, zero recomputation).
    Linear {
        /// Estimated tape footprint in bytes (`steps * bytes_per_step`).
        estimated_bytes: usize,
    },
    /// Tape exceeds budget; use the optimal Griewank–Walther binomial [`RevolvePlan`].
    Checkpointed(RevolvePlan),
}

impl TapeStrategy {
    /// Converts this strategy into the corresponding [`VjpTapePolicy`].
    #[must_use]
    pub const fn to_vjp_tape_policy(&self) -> VjpTapePolicy {
        match self {
            Self::Linear { .. } => VjpTapePolicy::LinearTape,
            Self::Checkpointed(plan) => plan.to_vjp_tape_policy(),
        }
    }
}

/// Configuration for higher-order Hessian-vector product [`hvp_function`] / [`hvp_module`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HvpConfig {
    /// Configuration for the inner reverse-mode `gradient(f)` pass.
    pub vjp: VjpConfig,
    /// Whether to run [`optimize_ad_module`] between `gradient` and `jvp` (and after `jvp`).
    pub run_ad_opt: bool,
    /// When `false` (default), returns only `H(x) * v`; when `true`, returns `(grad(x), H(x) * v)`.
    pub return_grad_and_hvp: bool,
}

impl HvpConfig {
    /// Default strict-IEEE HVP configuration with AD optimization enabled.
    #[must_use]
    pub fn strict_ieee(not_differentiable_sym: SymId) -> Self {
        Self {
            vjp: VjpConfig::strict_ieee(not_differentiable_sym),
            run_ad_opt: true,
            return_grad_and_hvp: false,
        }
    }

    /// Opt-in `#reals` HVP configuration with AD optimization enabled.
    #[must_use]
    pub fn reals(not_differentiable_sym: SymId) -> Self {
        Self {
            vjp: VjpConfig::reals(not_differentiable_sym),
            run_ad_opt: true,
            return_grad_and_hvp: false,
        }
    }

    /// Attaches an elementary math catalog to the inner `gradient` pass.
    #[must_use]
    pub fn with_math(mut self, math: JvpMathCatalog) -> Self {
        self.vjp.math = math;
        self
    }

    /// Sets the `Theta` loop tape/checkpointing policy for the inner `gradient` pass.
    #[must_use]
    pub const fn with_tape_policy(mut self, policy: VjpTapePolicy) -> Self {
        self.vjp.tape_policy = policy;
        self
    }

    /// Enables or disables intermediate/post AD ZIR optimization.
    #[must_use]
    pub const fn with_ad_opt(mut self, enabled: bool) -> Self {
        self.run_ad_opt = enabled;
        self
    }

    /// Selects whether the emitted HVP entry returns `(grad(x), H(x) * v)` or `H(x) * v`.
    #[must_use]
    pub const fn with_return_grad_and_hvp(mut self, both: bool) -> Self {
        self.return_grad_and_hvp = both;
        self
    }
}

/// Result of composing `hvp(f) = jvp(gradient(f))`.
#[derive(Clone, Debug)]
pub struct HvpResult {
    /// Final validated [`ZirModule`] whose entry is [`Self::hvp_func`].
    pub module: ZirModule,
    /// Intermediate `gradient(f)` [`FuncId`] inside the pre-JVP module.
    pub grad_func: FuncId,
    /// Final `hvp(f): (x..., v...) -> H(x)*v` (or `(grad(x), H(x)*v)`) [`FuncId`].
    pub hvp_func: FuncId,
    /// Reverse-mode `gradient(f)` pass metrics.
    pub vjp_stats: VjpStats,
    /// Intermediate AD optimization metrics (when `run_ad_opt` is enabled).
    pub opt_stats: Option<AdOptStats>,
    /// Forward-mode `jvp(gradient(f))` pass metrics.
    pub jvp_stats: JvpStats,
}

/// Composes `hvp(root) = jvp(gradient(root))` over `module`, returning a
/// validated [`ZirModule`] whose entry computes `H_root(x) * v` (or
/// `(grad_root(x), H_root(x) * v)` when `config.return_grad_and_hvp == true`).
pub fn hvp_function(
    module: &ZirModule,
    root: FuncId,
    config: &HvpConfig,
) -> Result<HvpResult, AdOptError> {
    let grad_res = gradient_function(module, root, &config.vjp)?;
    let grad_func = grad_res.vjp_func_of(root).unwrap_or(root);
    let ad_opt_cfg = AdOptConfig {
        mode: config.vjp.mode,
        fold_tuple_projections: true,
        eliminate_dead_nodes: true,
    };
    let (grad_mod, opt_stats) = if config.run_ad_opt {
        let opt = optimize_ad_module(&grad_res.module, &ad_opt_cfg)?;
        (opt.module, Some(opt.stats))
    } else {
        (grad_res.module, None)
    };
    let jvp_cfg = JvpConfig {
        mode: config.vjp.mode,
        kink_policy: config.vjp.kink_policy,
        math: grad_res.primal_math_catalog,
    };
    let jvp_res = jvp_function(&grad_mod, grad_func, &jvp_cfg)?;
    let jvp_func = jvp_res.jvp_func_of(grad_func).unwrap_or(grad_func);
    let (mut final_mod, hvp_func) = if config.return_grad_and_hvp {
        (jvp_res.module, jvp_func)
    } else {
        let (b, wrap_fid) = build_hvp_projection_wrapper(&jvp_res.module, jvp_func);
        (b.finish()?, wrap_fid)
    };
    final_mod.entry = Some(hvp_func);
    if config.run_ad_opt {
        final_mod = optimize_ad_module(&final_mod, &ad_opt_cfg)?.module;
    } else {
        validate_module(&final_mod)?;
    }
    Ok(HvpResult {
        module: final_mod,
        grad_func,
        hvp_func,
        vjp_stats: grad_res.stats,
        opt_stats,
        jvp_stats: jvp_res.stats,
    })
}

/// Composes `hvp` for the entry function of `module` (defaulting to `FuncId(0)`
/// when `module.entry` is `None`).
pub fn hvp_module(module: &ZirModule, config: &HvpConfig) -> Result<HvpResult, AdOptError> {
    hvp_function(module, module.entry.unwrap_or(FuncId(0)), config)
}

fn build_hvp_projection_wrapper(src: &ZirModule, jvp_func: FuncId) -> (rebuild::AdBuilder, FuncId) {
    let fdef = src.funcs.as_slice()[jvp_func.0 as usize];
    let jvp_body = &src.regions.as_slice()[fdef.body.0 as usize];
    let pair_ty = jvp_body
        .results
        .first()
        .and_then(|&v| src.edge_fact(v))
        .map_or(ZirType::Unknown, |f| f.ty.clone());
    let hvp_ty = match &pair_ty {
        ZirType::Tuple(es) => es.get(1).cloned().unwrap_or(ZirType::Unknown),
        _ => pair_ty.clone(),
    };
    let specs = rebuild::region_param_specs(src, fdef.body);
    let max_sym = src
        .funcs
        .iter_enumerated()
        .map(|(_, f)| f.name.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut b = rebuild::copy_module_into_builder(src);
    let (wrap_fid, wrap_body, wrap_params) =
        b.begin_function(SymId(max_sym), &specs, true, fdef.span);
    let sp = Span::synthetic();
    let call_outs = b.emit_apply(
        wrap_body,
        ApplyTarget::Direct(jvp_func),
        &wrap_params,
        &[EdgeFact::typed(pair_ty)],
        sp,
    );
    let res_val = b.emit_prim(
        wrap_body,
        PrimOp::TupleGet(1),
        &[call_outs[0]],
        EdgeFact::typed(hvp_ty),
        sp,
    );
    b.set_region_results(wrap_body, &[res_val]);
    b.set_entry(wrap_fid);
    (b, wrap_fid)
}
