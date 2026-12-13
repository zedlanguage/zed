//! Production `--opt release` bidirectional ZIR <-> E-Graph saturation,
//! Knuth–Dijkstra + DAG-sharing & Newtonian semiring cost extraction
//! (`zed_opt::egraph` + `zed_opt::newton_fix`), strict `@cryptosafe`/`Wipe`/IEEE
//! float isolation, `BoundaryRepr` preservation, and independent fail-closed
//! `zed_verify::egraph_verify` certificate replay (`R7-02a`).

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_intern::Interner;
use zed_opt::egraph::cert::{emit_egraph_cert_for_extracted, rules_to_verified_custom};
use zed_opt::egraph::zir_bridge::{
    ZirBridgeError, ZirConvergeConfig, emit_extracted_to_zir_module, lower_zir_func_to_egraph,
};
use zed_opt::egraph::{
    BackoffScheduler, DefaultCostModel, EClassId, EGraph, EGraphError, EGraphRewriteRule,
    ExtractedDag, ExtractedNode, ProofLawFlag, SaturationReport, distributive_rule,
    extract_acyclic, extract_dag_aware, standard_algebraic_rules,
};
use zed_opt::newton_fix::NewtonConfig;
use zed_verify::egraph_verify::{
    CertLawFlags, CertSort, EGraphCert, EGraphVerifyReport, VerifyPolicy, verify_egraph_cert,
};
use zed_zir::{FuncDef, FuncId, Region, ZirModule, ZirType};

pub use super::egraph_newton::solve_egraph_newton_costs;
use super::egraph_newton::splice_and_verify_boundaries;
use crate::DriverError;
use crate::oracle_opt::ensure_proved_grade;

/// Configuration for [`egraph_pass_with_config`].
#[derive(Clone, Debug)]
pub struct EGraphPassConfig {
    /// Underlying ZIR <-> E-Graph bridge limits, scheduler, extraction, and cert config.
    pub converge: ZirConvergeConfig,
    /// Use DAG-sharing-aware bottom-up refinement on top of Knuth–Dijkstra (`true` by default).
    pub use_dag_aware_extract: bool,
    /// Cross-check optimal e-class costs using `zed_opt::newton_fix` (`true` by default).
    pub run_newton_cost_check: bool,
    /// Skip `@cryptosafe` functions completely instead of saturating with secret-safe rules only.
    pub skip_cryptosafe: bool,
    /// Newtonian Tarjan-SCC fixpoint solver caps.
    pub newton: NewtonConfig,
}

impl Default for EGraphPassConfig {
    fn default() -> Self {
        Self {
            converge: ZirConvergeConfig::default(),
            use_dag_aware_extract: true,
            run_newton_cost_check: true,
            skip_cryptosafe: false,
            newton: NewtonConfig::default(),
        }
    }
}

/// One verified per-function e-graph certificate recorded on [`crate::CompiledUnit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EGraphCertEntry {
    /// Function handle in the residual module.
    pub func_id: FuncId,
    /// Resolved function name.
    pub func_name: String,
    /// `true` iff this function carried the `@cryptosafe` tag.
    pub is_cryptosafe: bool,
    /// Explicit algebraic rewrite rule merges applied.
    pub rule_merges: usize,
    /// Total merges applied (rules + constant folds + AC reductions).
    pub total_merges: usize,
    /// Tarjan SCCs solved by `zed_opt::newton_fix` on this function's saturated e-graph.
    pub newton_sccs: usize,
    /// Tree cost certified by Knuth–Dijkstra / Newtonian semiring extraction.
    pub root_tree_cost: u64,
    /// DAG-shared cost of the extracted representation (`<= root_tree_cost`).
    pub root_dag_cost: u64,
    /// Canonical α-invariant digest of the converged single-function ZIR.
    pub canonical_digest: Digest,
    /// Compact union-explanation proof certificate emitted by `zed-opt`.
    pub cert: EGraphCert,
    /// Independent `zed_verify::egraph_verify` replay verdict (`Grade::Proved`).
    pub verify_report: EGraphVerifyReport,
}

/// Result of running [`egraph_pass`] or [`egraph_pass_with_config`] over a module.
#[derive(Clone, Debug)]
pub struct EGraphPassOutput {
    /// Number of functions saturated, extracted, and independently verified.
    pub funcs: usize,
    /// Total explicit rule merges across all saturated functions.
    pub merges: usize,
    /// Number of functions whose bodies were replaced in the spliced module.
    pub replaced_funcs: usize,
    /// Number of `@cryptosafe` functions skipped untouched.
    pub cryptosafe_skipped: usize,
    /// Total Tarjan SCCs solved by Newtonian semiring extraction.
    pub newton_sccs: usize,
    /// Independently verified `EGraphCert` entries across converged functions.
    pub certs: Vec<EGraphCertEntry>,
    /// Spliced, compacted, and `BoundaryRepr`-verified module when any function changed.
    pub module: Option<ZirModule>,
}

/// Returns `true` strictly for explicitly non-fatal e-graph skip reasons
/// (unsupported ZIR ops/types/regions, non-single-result functions, or arena
/// budget caps). Proof-emission, extraction, reconstruction, and integrity
/// errors ALWAYS return `false` so callers fail closed.
pub(crate) const fn is_skippable_egraph_err(err: &ZirBridgeError) -> bool {
    match err {
        ZirBridgeError::InvalidFunction { .. } | ZirBridgeError::UnsupportedNode { .. } => true,
        ZirBridgeError::EGraph(
            EGraphError::NodeLimitExceeded { .. }
            | EGraphError::ClassLimitExceeded { .. }
            | EGraphError::RebuildLimitExceeded { .. }
            | EGraphError::AcArityLimitExceeded { .. },
        ) => true,
        ZirBridgeError::EGraph(
            EGraphError::InvalidLimits { .. }
            | EGraphError::InvalidClassId { .. }
            | EGraphError::InvalidNodeId { .. }
            | EGraphError::SecretInvariantViolation { .. }
            | EGraphError::UnionFindCapacity(_),
        )
        | ZirBridgeError::Ematch(_)
        | ZirBridgeError::Saturation(_)
        | ZirBridgeError::Extract(_)
        | ZirBridgeError::CertEmit(_)
        | ZirBridgeError::Reconstruct { .. }
        | ZirBridgeError::Zir(_) => false,
    }
}

/// Saturates every pure scalar function of `module` through the e-graph with
/// default DAG-aware + Newtonian semiring extraction and strict independent
/// `zed_verify::egraph_verify` replay.
///
/// # Errors
/// Fails closed on any non-skippable bridge error, Newton cost inconsistency,
/// `BoundaryRepr` violation, or certificate replay failure.
pub fn egraph_pass(
    module: &ZirModule,
    interner: &Interner,
    cfg: &ZirConvergeConfig,
) -> Result<EGraphPassOutput, DriverError> {
    egraph_pass_with_config(
        module,
        interner,
        &EGraphPassConfig {
            converge: cfg.clone(),
            ..EGraphPassConfig::default()
        },
    )
}

/// Configurable entrypoint for [`egraph_pass`] exposing DAG-aware extraction,
/// Newtonian semiring verification, and `@cryptosafe` skip control.
///
/// # Errors
/// Fails closed on any non-skippable bridge error, illegal float rewrite,
/// Newton cost inconsistency, `BoundaryRepr` drift, or certificate rejection.
pub fn egraph_pass_with_config(
    module: &ZirModule,
    interner: &Interner,
    cfg: &EGraphPassConfig,
) -> Result<EGraphPassOutput, DriverError> {
    let (mut funcs, mut merges, mut cryptosafe_skipped, mut newton_sccs) = (0usize, 0usize, 0, 0);
    let mut certs = Vec::new();
    let (mut replacements, mut subdag_cands) = (Vec::new(), Vec::new());
    let mut is_cs = vec![false; module.funcs.len()];
    for &cf in &module.cryptosafe_funcs {
        if let Some(slot) = is_cs.get_mut(cf.0 as usize) {
            *slot = true;
        }
    }
    for (idx, &cs) in is_cs.iter().enumerate() {
        let fid = FuncId(u32::try_from(idx).unwrap_or(u32::MAX));
        if cfg.skip_cryptosafe && cs {
            cryptosafe_skipped += 1;
            continue;
        }
        if let Some((entry, extracted, should_replace)) =
            converge_single_func_cs(module, fid, cs, cfg, interner)?
        {
            funcs += 1;
            merges += entry.rule_merges;
            newton_sccs += entry.newton_sccs;
            certs.push(entry);
            if should_replace {
                replacements.push((fid, extracted));
            }
        } else {
            subdag_cands.push((fid, cs));
        }
    }
    let mut replaced_funcs = replacements.len();
    let mut spliced = (!replacements.is_empty())
        .then(|| splice_and_verify_boundaries(module, &replacements, interner))
        .transpose()?;
    let base_ref = spliced.as_ref().unwrap_or(module);
    let mut acc = super::egraph_subdag::SubdagAccum {
        funcs: &mut funcs,
        merges: &mut merges,
        replaced_funcs: &mut replaced_funcs,
        newton_sccs: &mut newton_sccs,
        certs: &mut certs,
    };
    if let Some(sd_mod) =
        super::egraph_subdag::run_subdag_pass(base_ref, &subdag_cands, cfg, interner, &mut acc)?
    {
        spliced = Some(sd_mod);
    }
    Ok(EGraphPassOutput {
        funcs,
        merges,
        replaced_funcs,
        cryptosafe_skipped,
        newton_sccs,
        certs,
        module: spliced,
    })
}

/// Replays `cert` under the strict default policy and requires `Grade::Proved`.
///
/// # Errors
/// Returns [`DriverError`] when replay rejects `cert` or grades it below `Proved`.
pub fn check_egraph_cert(cert: &EGraphCert) -> Result<(), DriverError> {
    check_egraph_cert_with_policy(cert, &VerifyPolicy::strict_default()).map(|_| ())
}

/// Replays `cert` under an explicit [`VerifyPolicy`] and requires `Grade::Proved`.
///
/// # Errors
/// Returns [`DriverError`] when replay rejects `cert` or grades it below `Proved`.
pub fn check_egraph_cert_with_policy(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
) -> Result<EGraphVerifyReport, DriverError> {
    let report = verify_egraph_cert(cert, policy).map_err(egraph_err_val)?;
    ensure_proved_grade(report.grade)?;
    Ok(report)
}

pub(super) struct SaturatedFunc {
    pub(super) rules: Vec<EGraphRewriteRule>,
    pub(super) saturation: SaturationReport,
    pub(super) extracted: ExtractedDag,
    pub(super) newton_sccs: usize,
}

struct FuncConvergeCtx<'a> {
    module: &'a ZirModule,
    fid: FuncId,
    fdef: &'a FuncDef,
    region: &'a Region,
    is_cryptosafe: bool,
    secret_params: &'a [u32],
    result_type: &'a ZirType,
}

#[cfg(test)]
pub(super) fn converge_single_func(
    module: &ZirModule,
    fid: FuncId,
    cfg: &EGraphPassConfig,
    interner: &Interner,
) -> Result<Option<(EGraphCertEntry, ExtractedDag, bool)>, DriverError> {
    converge_single_func_cs(module, fid, module.is_cryptosafe_func(fid), cfg, interner)
}

fn converge_single_func_cs(
    module: &ZirModule,
    fid: FuncId,
    is_cryptosafe: bool,
    cfg: &EGraphPassConfig,
    interner: &Interner,
) -> Result<Option<(EGraphCertEntry, ExtractedDag, bool)>, DriverError> {
    let Some(fdef) = module.funcs.get(fid) else {
        return Ok(None);
    };
    let Some(region) = module.regions.get(fdef.body) else {
        return Ok(None);
    };
    if region.results.len() != 1 {
        return Ok(None);
    }
    let secret_params = collect_secret_params(is_cryptosafe, region.params.len(), cfg);
    let mut eg = EGraph::with_capacity(region.nodes.len() * 4 + 16, cfg.converge.limits)
        .map_err(egraph_err_val)?;
    let root = match lower_zir_func_to_egraph(module, fid, &mut eg, &secret_params) {
        Ok(r) => r,
        Err(err) if is_skippable_egraph_err(&err) => return Ok(None),
        Err(err) => return Err(egraph_err(&err)),
    };
    if let Err(err) = eg.rebuild() {
        let bridge = ZirBridgeError::EGraph(err);
        if is_skippable_egraph_err(&bridge) {
            return Ok(None);
        }
        return Err(egraph_err(&bridge));
    }

    let result_type = module.edge_facts[region.results[0].0 as usize].ty.clone();
    let result_is_float = matches!(result_type, ZirType::F64 | ZirType::F32);
    let sat = saturate_and_extract(&mut eg, root, result_is_float, cfg)?;
    let fctx = FuncConvergeCtx {
        module,
        fid,
        fdef,
        region,
        is_cryptosafe,
        secret_params: &secret_params,
        result_type: &result_type,
    };
    certify_and_emit(&fctx, &eg, root, sat, cfg, interner).map(Some)
}

pub(super) fn saturate_and_extract(
    eg: &mut EGraph,
    root: EClassId,
    result_is_float: bool,
    cfg: &EGraphPassConfig,
) -> Result<SaturatedFunc, DriverError> {
    let mut rules = standard_algebraic_rules();
    if cfg.converge.include_distributive {
        rules.push(distributive_rule());
    }
    rules.extend(cfg.converge.extra_rules.iter().cloned());

    let mut sched_cfg = cfg.converge.scheduler;
    sched_cfg.active_flags = sched_cfg.active_flags.without(ProofLawFlag::ApproxOrReals);
    let saturation = BackoffScheduler::new(sched_cfg)
        .map_err(egraph_err_val)?
        .saturate(eg, &rules)
        .map_err(egraph_err_val)?;

    if result_is_float && saturation.rule_merges > 0 {
        return Err(egraph_err(
            &"strict IEEE float function underwent unauthorized e-graph rule rewrite",
        ));
    }

    let model = DefaultCostModel::default();
    let extracted = if cfg.use_dag_aware_extract {
        extract_dag_aware(eg, root, &model, cfg.converge.extract)
    } else {
        extract_acyclic(eg, root, &model, cfg.converge.extract)
    }
    .map_err(egraph_err_val)?;

    let newton_sccs = if cfg.run_newton_cost_check {
        let (newton_cost, sccs) = solve_egraph_newton_costs(eg, root, &model, cfg.newton)?;
        if newton_cost > extracted.total_tree_cost {
            return Err(egraph_err(
                &"newtonian semiring cost bound exceeded extracted tree cost",
            ));
        }
        sccs
    } else {
        0
    };
    Ok(SaturatedFunc {
        rules,
        saturation,
        extracted,
        newton_sccs,
    })
}

fn certify_and_emit(
    fctx: &FuncConvergeCtx<'_>,
    eg: &EGraph,
    root: EClassId,
    sat: SaturatedFunc,
    cfg: &EGraphPassConfig,
    interner: &Interner,
) -> Result<(EGraphCertEntry, ExtractedDag, bool), DriverError> {
    let param_types: Vec<ZirType> = fctx
        .region
        .params
        .iter()
        .map(|v| fctx.module.edge_facts[v.0 as usize].ty.clone())
        .collect();
    let result_is_float = matches!(fctx.result_type, ZirType::F64 | ZirType::F32);
    let (cert_cfg, policy) = build_cert_and_policy(cfg, &param_types, fctx.secret_params);
    let cert = emit_egraph_cert_for_extracted(eg, root, &sat.extracted, &sat.rules, &cert_cfg)
        .map_err(egraph_err_val)?;
    let verify_report = check_egraph_cert_with_policy(&cert, &policy)?;
    let (_canon_mod, canonical_digest) = emit_extracted_to_zir_module(
        &sat.extracted,
        fctx.fdef.name,
        &param_types,
        fctx.result_type,
        interner,
    )
    .map_err(egraph_err_val)?;

    let extracted_ops = sat
        .extracted
        .nodes
        .iter()
        .filter(|n| !matches!(n, ExtractedNode::Var(_)))
        .count();
    let should_replace = sat.saturation.total_merges > 0
        || extracted_ops < fctx.region.nodes.len()
        || (!result_is_float
            && !verify_report.root_is_float
            && super::egraph_subdag::region_has_ac_op(fctx.module, fctx.region));

    let entry = EGraphCertEntry {
        func_id: fctx.fid,
        func_name: interner.resolve_or_empty(fctx.fdef.name).to_owned(),
        is_cryptosafe: fctx.is_cryptosafe,
        rule_merges: sat.saturation.rule_merges,
        total_merges: sat.saturation.total_merges,
        newton_sccs: sat.newton_sccs,
        root_tree_cost: sat.extracted.total_tree_cost,
        root_dag_cost: sat.extracted.total_dag_cost,
        canonical_digest,
        cert,
        verify_report,
    };
    Ok((entry, sat.extracted, should_replace))
}

fn collect_secret_params(
    is_cryptosafe: bool,
    param_count: usize,
    cfg: &EGraphPassConfig,
) -> Vec<u32> {
    let mut secrets = cfg.converge.secret_params.clone();
    if is_cryptosafe {
        secrets.extend((0..param_count).filter_map(|i| u32::try_from(i).ok()));
    }
    secrets.sort_unstable();
    secrets.dedup();
    secrets
}

pub(super) fn build_cert_and_policy(
    cfg: &EGraphPassConfig,
    param_types: &[ZirType],
    secret_params: &[u32],
) -> (zed_opt::egraph::cert::CertEmitConfig, VerifyPolicy) {
    let mut cert_cfg = cfg.converge.cert.clone();
    let clean_bits = cert_cfg.active_flags.bits() & !CertLawFlags::APPROX_OR_REALS_BIT;
    cert_cfg.active_flags =
        CertLawFlags::from_bits(clean_bits).unwrap_or(CertLawFlags::EXACT_DEFAULT);
    if cfg.converge.include_distributive {
        cert_cfg.active_flags = cert_cfg
            .active_flags
            .with_bits(CertLawFlags::DISTRIBUTIVE_BIT);
    }
    cert_cfg.extra_secret_vars.extend_from_slice(secret_params);
    cert_cfg.extra_secret_vars.sort_unstable();
    cert_cfg.extra_secret_vars.dedup();
    if cert_cfg.var_sorts.is_empty() {
        cert_cfg.var_sorts = derive_var_sorts(param_types);
    }

    let mut policy = VerifyPolicy::strict_default()
        .with_secret_vars(cert_cfg.extra_secret_vars.clone())
        .with_var_sorts(cert_cfg.var_sorts.clone());
    if cfg.converge.include_distributive {
        policy = policy.allow_distributive();
    }
    if !cfg.converge.extra_rules.is_empty() {
        policy = policy.with_custom_rules(rules_to_verified_custom(&cfg.converge.extra_rules));
    }
    (cert_cfg, policy)
}

pub(super) fn derive_var_sorts(param_types: &[ZirType]) -> Vec<(u32, CertSort)> {
    param_types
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
        .collect()
}

pub(crate) fn egraph_err(err: &dyn std::fmt::Display) -> DriverError {
    DriverError::Runtime(format!("e-graph pass failed: {err}"))
}

pub(crate) fn egraph_err_val<E: std::fmt::Display>(err: E) -> DriverError {
    egraph_err(&err)
}
