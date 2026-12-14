//! Step 9B ML compiler-pushdown planning bridge for [`crate::middle_end`].
//!
//! Runs [`zed_opt::quant_gemm_fuse::plan_quant_kernels`],
//! [`zed_opt::online_reduce_fuse::plan_reduce_fusion`], and
//! [`zed_opt::vmap_batch_lift::plan_batch_lifts`] in read-only `O(V + E)` mode
//! on release ZIR modules and records the recognized kernel counts into
//! [`crate::middle_end::MiddleEndReport`].

use zed_opt::online_reduce_fuse::{ReduceFuseConfig, plan_reduce_fusion};
use zed_opt::quant_gemm_fuse::{QuantFuseConfig, plan_quant_kernels};
use zed_opt::vmap_batch_lift::{BatchLiftConfig, plan_batch_lifts};
use zed_zir::ZirModule;

/// Summary counts from the Step 9B ML compiler-pushdown planners.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MlPlanCounts {
    /// Quantized GEMV/GEMM kernels recognized by `quant_gemm_fuse`.
    pub quant_kernels: usize,
    /// Online reduction fusions recognized by `online_reduce_fuse`.
    pub reduce_fusions: usize,
    /// Vectorized `vmap` batch lifts recognized by `vmap_batch_lift`.
    pub batch_lifts: usize,
}

/// Runs the three Step 9B ML planners on a validated `module`, failing closed to
/// zero counts if any planner declines the module.
pub(crate) fn run_ml_pushdown_planners(module: &ZirModule) -> MlPlanCounts {
    let quant_kernels =
        plan_quant_kernels(module, &QuantFuseConfig::default()).map_or(0, |r| r.kernels.len());
    let reduce_fusions =
        plan_reduce_fusion(module, None, &ReduceFuseConfig::default()).map_or(0, |r| r.plans.len());
    let batch_lifts =
        plan_batch_lifts(module, &BatchLiftConfig::default()).map_or(0, |r| r.plans.len());
    MlPlanCounts {
        quant_kernels,
        reduce_fusions,
        batch_lifts,
    }
}
