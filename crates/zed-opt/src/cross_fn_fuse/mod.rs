//! Inter-procedural producer-consumer collection deforestation and consumer
//! hoisting pass (`Wave O24`: `consume(produce(xs))` -> zero-RAM register streaming).
//!
//! Classifies pure non-recursive functions in `O(V + E)` into [`CollectionRole`]s,
//! matches non-escaping vertical call chains and horizontal multi-consumer fan-outs,
//! inlines candidate call clusters on detached region clones, hoists counted stream
//! consumers directly into `ArrayPush` producers (with downstream Weld/`rec_fuse`
//! fallback), and rolls back atomically on miss so code size never bloats.

#![forbid(unsafe_code)]

mod analyze;
mod clone;
mod hoist;
mod hoist_consumer;
mod hoist_emit;
mod hoist_intra;
#[cfg(test)]
mod hoist_intra_cov_tests;
mod hoist_map;
mod hoist_map_emit;
mod hoist_map_entries;
mod hoist_map_match;
mod hoist_map_pipe;
mod hoist_parfold;
mod hoist_parfold_emit;
mod hoist_range;
mod hoist_set;
mod hoist_slice;
mod hoist_zip;
mod lower;
#[cfg(test)]
mod map_entries_cov_tests;
#[cfg(test)]
mod map_fuse_tests;
mod map_key_injective;
mod role_scan;
mod simplify;
mod sites;
#[cfg(test)]
mod tests;
#[cfg(test)]
#[path = "cov_a_tests.rs"]
mod tests_cov_a;
#[cfg(test)]
#[path = "cov_b_tests.rs"]
mod tests_cov_b;
#[cfg(test)]
#[path = "cov_c_tests.rs"]
mod tests_cov_c;
#[cfg(test)]
#[path = "cov_d_tests.rs"]
mod tests_cov_d;
#[cfg(test)]
#[path = "cov_e_tests.rs"]
mod tests_cov_e;
#[cfg(test)]
#[path = "cov_f_tests.rs"]
mod tests_cov_f;
#[cfg(test)]
#[path = "cov_g_tests.rs"]
mod tests_cov_g;
#[cfg(test)]
#[path = "cov_h_tests.rs"]
mod tests_cov_h;
#[cfg(test)]
#[path = "cov_i_tests.rs"]
mod tests_cov_i;
#[cfg(test)]
#[path = "cov_j_tests.rs"]
mod tests_cov_j;
#[cfg(test)]
#[path = "cov_k_tests.rs"]
mod tests_cov_k;
#[cfg(test)]
#[path = "cov_l_tests.rs"]
mod tests_cov_l;
#[cfg(test)]
#[path = "cov_m_tests.rs"]
mod tests_cov_m;
#[cfg(test)]
#[path = "cov_n_tests.rs"]
mod tests_cov_n;
#[cfg(test)]
#[path = "cov_o_tests.rs"]
mod tests_cov_o;
#[cfg(test)]
#[path = "cov_p_tests.rs"]
mod tests_cov_p;
#[cfg(test)]
#[path = "guards_tests.rs"]
mod tests_guards;

pub use self::analyze::{CollectionRole, classify_module_collection_roles};

use zed_intern::Interner;
use zed_zir::{ZirModule, validate_module};

use crate::OptError;

use self::analyze::analyze_module_funcs;
use self::lower::lower_cross_function_fusions;

/// Default maximum RVSDG node count for a fusible producer or consumer callee.
pub const DEFAULT_MAX_CALLEE_NODES: usize = 256;

/// Default maximum RVSDG node growth permitted within a single caller function.
pub const DEFAULT_MAX_CALLER_GROWTH: usize = 512;

/// Deterministic configuration for [`fuse_cross_function_collections`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossFnFuseConfig {
    /// Master enable flag (`false` leaves `module` untouched).
    pub enabled: bool,
    /// Maximum node count for any inlined collection producer or consumer callee.
    pub max_callee_nodes: usize,
    /// Maximum cumulative inlined node budget per caller function.
    pub max_caller_growth: usize,
    /// Optional explicit module-wide growth cap (`None` => `max(1024, 4 * |V|)`).
    pub max_module_growth: Option<usize>,
    /// Enables horizontal multi-consumer fusion (`g(p), h(p)` sharing `p = produce(xs)`).
    pub enable_horizontal: bool,
    /// Enables source-free / range-generator stream hoisting (`sum_all(gen_squares(n))`).
    pub enable_range_hoist: bool,
}

impl Default for CrossFnFuseConfig {
    fn default() -> Self {
        Self::release()
    }
}

impl CrossFnFuseConfig {
    /// Standard `MiddleEndLevel::Release` configuration.
    #[must_use]
    pub const fn release() -> Self {
        Self {
            enabled: true,
            max_callee_nodes: DEFAULT_MAX_CALLEE_NODES,
            max_caller_growth: DEFAULT_MAX_CALLER_GROWTH,
            max_module_growth: None,
            enable_horizontal: true,
            enable_range_hoist: true,
        }
    }

    /// Disabled configuration (`Off` / `Debug` / fuel-bounded builds).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            ..Self::release()
        }
    }

    pub(super) fn effective_module_budget(&self, node_count: usize) -> usize {
        self.max_module_growth
            .unwrap_or_else(|| node_count.saturating_mul(4).max(1024))
    }
}

/// Summary counters emitted by [`fuse_cross_function_collections`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CrossFnFuseStats {
    /// Total inter-procedural collection fusion clusters committed.
    pub cross_fn_collections_fused: usize,
    /// Total intermediate collection allocations eliminated across committed fusions.
    pub cross_fn_intermediate_arrays_eliminated: usize,
    /// Number of Law M1 point-query Map inversions applied (`MapGet`/`MapContains`).
    pub map_point_query_fusions: usize,
    /// Number of Law M2a/M2c injective-key Map stream/pipeline fusions applied.
    pub map_injective_stream_fusions: usize,
    /// Number of Law M2b duplicate-invariant / idempotent Map key folds applied.
    pub map_idempotent_fusions: usize,
    /// Number of Law M3 Set allocation elisions applied.
    pub set_fusions: usize,
    /// Total intermediate `Map` allocations eliminated across fused functions.
    pub cross_fn_intermediate_maps_eliminated: usize,
    /// Total intermediate `Set` allocations eliminated across fused functions.
    pub cross_fn_intermediate_sets_eliminated: usize,
    /// Total producer/consumer direct call sites inlined into committed fusions.
    pub inlined_calls: usize,
    /// Subset of fusions performing horizontal multi-consumer fan-out sharing.
    pub horizontal_fusions: usize,
    /// Subset of stream hoists operating over range or counter-generated producers.
    pub range_stream_hoists: usize,
    /// Fusions completed by downstream [`crate::fuse::fuse_module`].
    pub downstream_weld_fusions: usize,
    /// Fusions completed by downstream [`crate::rec_fuse::optimize_rec_fuse`].
    pub downstream_rec_fusions: usize,
    /// Candidate inlined clusters rolled back cleanly when fusion did not fire.
    pub rollbacks: usize,
    /// Producer sites skipped because the intermediate collection escaped.
    pub skipped_escaping: usize,
    /// Sites skipped to preserve `@cryptosafe` constant-time isolation boundaries.
    pub skipped_cryptosafe: usize,
    /// Sites skipped because caller or callee belonged to a recursive SCC.
    pub skipped_recursive: usize,
    /// Sites skipped due to port/impure/memoized/special callee constraints.
    pub skipped_impure_or_special: usize,
    /// Sites skipped due to callee, caller, or module node-growth caps.
    pub skipped_budget: usize,
}

impl CrossFnFuseStats {
    /// Total candidate sites skipped across all negative-control and budget categories.
    #[must_use]
    pub const fn total_skips(&self) -> usize {
        self.skipped_escaping
            + self.skipped_cryptosafe
            + self.skipped_recursive
            + self.skipped_impure_or_special
            + self.skipped_budget
    }
}

/// Complete output of [`fuse_cross_function_collections`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossFnFuseResult {
    /// Validated RVSDG module with fused cross-function pipelines.
    pub module: ZirModule,
    /// Pass execution and negative-control statistics.
    pub stats: CrossFnFuseStats,
    /// Pre-fusion [`CollectionRole`] classification of each function in `module`.
    pub roles: Vec<CollectionRole>,
}

/// Performs `O(V + E)` inter-procedural collection producer-consumer deforestation
/// and stream consumer hoisting over `module`, rolling back any candidate call site
/// that fails to eliminate an intermediate collection.
///
/// # Errors
/// Returns [`OptError::InvalidZir`] if `module` (or any fused output) fails
/// [`validate_module`], or [`OptError::InvalidCert`] if downstream Weld fusion
/// certificate validation fails.
pub fn fuse_cross_function_collections(
    module: &ZirModule,
    interner: &Interner,
    cfg: &CrossFnFuseConfig,
) -> Result<CrossFnFuseResult, OptError> {
    validate_module(module)?;
    let mut fa = analyze_module_funcs(module, cfg);
    if !cfg.enabled || cfg.max_callee_nodes == 0 || cfg.max_caller_growth == 0 {
        return Ok(CrossFnFuseResult {
            module: module.clone(),
            stats: CrossFnFuseStats::default(),
            roles: fa.roles,
        });
    }
    lower_cross_function_fusions(module, interner, cfg, &mut fa)
}

#[cfg(test)]
mod map_fuse_cov_a_tests;
#[cfg(test)]
mod map_fuse_cov_b_tests;
#[cfg(test)]
mod map_fuse_cov_c_tests;
#[cfg(test)]
mod map_fuse_cov_d_tests;
#[cfg(test)]
mod map_fuse_cov_e_tests;
#[cfg(test)]
mod map_fuse_cov_f_tests;
