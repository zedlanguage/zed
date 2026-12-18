//! Strictly iterative ZIR <-> E-Graph <-> canonical ZIR convergence bridge
//! (`R7-02a/egraph-scale`).
//!
//! Lowers pure, statically typed, total scalar single-result ZIR expression
//! functions into [`EGraph`] while enforcing:
//! - Strict purity (`Purity::Pure`) and concrete scalar typing (rejecting
//!   `Unknown`, `Union`, `Atom`, aggregates, and mixed-type operands so
//!   neither floats nor failure atoms can ever be confused or erased),
//! - Strict IEEE 754 float isolation (homogeneous `f64`/`f32` operations stay
//!   on non-associative IEEE-tagged nodes and never flatten into `AcMulti` or
//!   trigger exact-integer rules),
//! - Totality for partial integer ops (`Div`/`Mod` non-zero const RHS; `Shr`
//!   non-negative const RHS; `Shl`/`Pow` const RHS in `0..=64`),
//! - `@cryptosafe` secret parameter tagging (`eg.mark_secret`).

#![forbid(unsafe_code)]

mod emit;
mod emit_facts;
mod lower;
pub mod subdag;
mod subdag_lower;

pub use emit::{emit_extracted_to_zir_module, splice_extracted_funcs_into_module};
pub use lower::lower_zir_func_to_egraph;
pub use subdag::{
    PureSubdag, SubdagConfig, SubdagReplacement, collect_nested_regions,
    extract_pure_subdags_in_region,
};
pub use subdag_lower::{lower_pure_subdag_to_egraph, splice_extracted_subdags_into_module};

use thiserror::Error;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_verify::egraph_verify::{CertSort, EGraphCert};
use zed_zir::{FuncId, ZirError, ZirModule, ZirType};

use self::lower::resolve_single_result_func;
use super::cert::{CertEmitConfig, CertEmitError, emit_egraph_cert_for_extracted};
use super::core::EGraph;
use super::extract::{
    DefaultCostModel, ExtractConfig, ExtractError, ExtractedDag, extract_acyclic,
};
use super::hash::compute_canonical_digests;
use super::node::{EGraphError, EGraphLimits};
use super::pat::EmatchError;
use super::rules::{EGraphRewriteRule, distributive_rule, standard_algebraic_rules};
use super::scheduler::{BackoffScheduler, SaturationError, SaturationReport, SchedulerConfig};

/// Non-associative IEEE 754 float addition op tag (never flattened into `AcMulti`).
pub const TAG_IEEE_FADD: u32 = 0x1001;
/// Non-associative IEEE 754 float subtraction op tag (never matched by exact `x - x -> 0`).
pub const TAG_IEEE_FSUB: u32 = 0x1002;
/// Non-associative IEEE 754 float multiplication op tag (never flattened into `AcMulti`).
pub const TAG_IEEE_FMUL: u32 = 0x1003;
/// Non-associative IEEE 754 float division op tag.
pub const TAG_IEEE_FDIV: u32 = 0x1004;
/// IEEE 754 float unary negation op tag.
pub const TAG_IEEE_FNEG: u32 = 0x1005;
/// IEEE 754 float unary absolute value op tag.
pub const TAG_IEEE_FABS: u32 = 0x1006;

/// Fail-closed errors from ZIR <-> E-Graph lowering, convergence, and re-emission.
#[derive(Debug, Error)]
pub enum ZirBridgeError {
    /// Target function handle is invalid or its body lacks a single result value.
    #[error("invalid or non-single-result ZIR function {func:?}")]
    InvalidFunction {
        /// Offending function handle.
        func: FuncId,
    },
    /// Function body contains a node, type, effect, or partial op outside the pure total subset.
    #[error("unsupported ZIR construct in pure e-graph bridge: {detail}")]
    UnsupportedNode {
        /// Short description of the rejected construct.
        detail: &'static str,
    },
    /// E-graph arena insertion or rebuild failure.
    #[error(transparent)]
    EGraph(#[from] EGraphError),
    /// E-matching or backoff scheduler configuration failure.
    #[error(transparent)]
    Ematch(#[from] EmatchError),
    /// Equality saturation failure.
    #[error(transparent)]
    Saturation(#[from] SaturationError),
    /// Acyclic extraction failure.
    #[error(transparent)]
    Extract(#[from] ExtractError),
    /// Proof certificate emission failure.
    #[error(transparent)]
    CertEmit(#[from] CertEmitError),
    /// Post-extraction ZIR reconstruction integrity failure.
    #[error("failed to reconstruct ZIR from extracted e-graph DAG: {detail}")]
    Reconstruct {
        /// Short description of the reconstruction failure.
        detail: &'static str,
    },
    /// ZIR reconstruction or α-hashing failure.
    #[error(transparent)]
    Zir(#[from] ZirError),
}

/// Configuration for [`converge_zir_func`].
#[derive(Clone, Debug, Default)]
pub struct ZirConvergeConfig {
    /// E-graph arena limits.
    pub limits: EGraphLimits,
    /// Backoff equality-saturation scheduler settings.
    pub scheduler: SchedulerConfig,
    /// Cost-guided acyclic extraction settings.
    pub extract: ExtractConfig,
    /// Certificate emitter settings (`extra_secret_vars` is auto-unioned with `secret_params`).
    pub cert: CertEmitConfig,
    /// Additional verified custom rewrite rules appended to the standard catalog.
    pub extra_rules: Vec<EGraphRewriteRule>,
    /// Zero-based parameter indices marked `@cryptosafe` secret.
    pub secret_params: Vec<u32>,
    /// Include the optional expanding distributive rule (`id = 100`).
    pub include_distributive: bool,
}

/// Complete output of [`converge_zir_func`]: canonical ZIR module + α-digest,
/// extracted DAG, canonical e-graph digest, saturation report, and proof cert.
#[derive(Clone, Debug)]
pub struct ZirConvergeResult {
    /// Reconstructed canonical single-function ZIR module.
    pub canonical_module: ZirModule,
    /// α-invariant framed BLAKE3 digest of `canonical_module`.
    pub canonical_digest: Digest,
    /// Cost-optimal extracted acyclic DAG.
    pub extracted: ExtractedDag,
    /// Compact proof certificate connecting the input expression to `extracted`.
    pub cert: EGraphCert,
    /// Insertion-order-invariant canonical BLAKE3 digest of the saturated root class.
    pub egraph_digest: Digest,
    /// Deterministic backoff saturation telemetry.
    pub saturation: SaturationReport,
}

/// Runs the full `ZirModule -> EGraph -> saturate -> extract_acyclic ->
/// emit_egraph_cert_for_extracted -> canonical ZirModule + alpha_hash` pipeline.
pub fn converge_zir_func(
    module: &ZirModule,
    func: FuncId,
    cfg: &ZirConvergeConfig,
    interner: &Interner,
) -> Result<ZirConvergeResult, ZirBridgeError> {
    let (fdef, region) = resolve_single_result_func(module, func)?;
    let mut eg = EGraph::with_capacity(region.nodes.len() * 4 + 16, cfg.limits)?;
    let root = lower_zir_func_to_egraph(module, func, &mut eg, &cfg.secret_params)?;
    let _ = eg.rebuild()?;

    let param_types: Vec<ZirType> = region
        .params
        .iter()
        .map(|v| module.edge_facts[v.0 as usize].ty.clone())
        .collect();
    let result_type = module.edge_facts[region.results[0].0 as usize].ty.clone();

    let mut rules = standard_algebraic_rules();
    if cfg.include_distributive {
        rules.push(distributive_rule());
    }
    rules.extend(cfg.extra_rules.iter().cloned());

    let sched = BackoffScheduler::new(cfg.scheduler)?;
    let saturation = sched.saturate(&mut eg, &rules)?;
    let digests = compute_canonical_digests(&eg);
    let egraph_digest = digests.class_digest(&eg, root)?;
    let extracted = extract_acyclic(&eg, root, &DefaultCostModel::default(), cfg.extract)?;

    let mut cert_cfg = cfg.cert.clone();
    cert_cfg.extra_secret_vars.extend(&cfg.secret_params);
    cert_cfg.extra_secret_vars.sort_unstable();
    cert_cfg.extra_secret_vars.dedup();
    if cert_cfg.var_sorts.is_empty() {
        cert_cfg.var_sorts = param_types
            .iter()
            .enumerate()
            .filter_map(|(i, ty)| {
                let s = match ty {
                    ZirType::Int => CertSort::Int,
                    ZirType::Rat => CertSort::Rat,
                    ZirType::F64 => CertSort::F64,
                    ZirType::F32 => CertSort::F32,
                    ZirType::Bool => CertSort::Bool,
                    _ => return None,
                };
                u32::try_from(i).ok().map(|v| (v, s))
            })
            .collect();
    }
    let cert = emit_egraph_cert_for_extracted(&eg, root, &extracted, &rules, &cert_cfg)?;

    let (canonical_module, canonical_digest) =
        emit_extracted_to_zir_module(&extracted, fdef.name, &param_types, &result_type, interner)?;
    Ok(ZirConvergeResult {
        canonical_module,
        canonical_digest,
        extracted,
        cert,
        egraph_digest,
        saturation,
    })
}
