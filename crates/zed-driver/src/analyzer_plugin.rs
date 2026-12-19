//! Extensible `@analyzer` plugin bridge & immutable `libzed.meta` IR view schema
//! (`docs/TODO.md §10.3`).
//!
//! Core `zed-check` remains strictly `O(n log n)` with zero SMT or plugin hooks.
//! Custom analyzers run opt-in inside a deterministic, sandboxed `PortCaps = []`
//! environment under `@fuel` step budgets, read only the versioned immutable
//! [`MetaIrView`] (`libzed.meta/v1`), and return ONLY:
//! 1. Typed [`zed_diag::Diagnostic`] items with validated machine-applicable
//!    [`RepairEdit`] (`RepairOption`) menus, and/or
//! 2. Compact Rung-8 proof certificates ([`Rung8Certificate`]) independently
//!    verified in deterministic `O(|C|)` time by `zed-verify` without ever
//!    entering the trusted computing base.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use thiserror::Error;
use zed_diag::{DiagCode, Diagnostic, RepairOption, RepairSafety, Severity, TextEdit};
use zed_hash::{Digest, Hasher};
use zed_rt::PortCaps;
use zed_span::Span;
use zed_verify::{
    FarkasConclusion, LawContext, LinearWitness, ProofExpr, ProofKernel, ProofTerm, verify_farkas,
};

use crate::analyzer_plugin_meta::validate_analyzer_output;
pub use crate::analyzer_plugin_meta::{
    LIBZED_META_SCHEMA_VERSION, META_VIEW_DOMAIN, MetaDeclKind, MetaDeclView, MetaIrView,
    MetaScopeEntry, MetaZirFuncView, build_meta_ir_view,
};
use crate::pipeline::{CompiledUnit, RunConfig, run_jit};

/// Default deterministic `@fuel` step budget for a single analyzer invocation.
pub const DEFAULT_ANALYZER_FUEL: u64 = 100_000;
/// Default upper bound on diagnostics accepted from one analyzer run.
pub const DEFAULT_MAX_ANALYZER_DIAGS: usize = 256;
/// Default upper bound on Rung-8 certificates accepted from one analyzer run.
pub const DEFAULT_MAX_ANALYZER_CERTS: usize = 64;

/// Backwards-aligned alias for machine-applicable repair edits emitted by analyzers.
pub type RepairEdit = TextEdit;

/// Fail-closed errors returned by the `@analyzer` sandbox bridge.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum AnalyzerError {
    /// Analyzer requested non-empty `PortCaps`; sandbox enforces `PortCaps = []`.
    #[error(
        "analyzer `{analyzer}` requested non-empty PortCaps ({caps:?}); sandbox requires PortCaps = []"
    )]
    NonEmptyPortCaps {
        /// Analyzer name.
        analyzer: String,
        /// Forbidden requested capabilities.
        caps: Box<PortCaps>,
    },
    /// Analyzer configured with zero fuel budget.
    #[error("analyzer `{analyzer}` configured with zero @fuel budget")]
    ZeroFuelBudget {
        /// Analyzer name.
        analyzer: String,
    },
    /// Analyzer exhausted its deterministic `@fuel` step budget.
    #[error("analyzer `{analyzer}` exhausted @fuel budget ({budget} steps)")]
    FuelExhausted {
        /// Analyzer name.
        analyzer: String,
        /// Configured fuel limit.
        budget: u64,
    },
    /// Analyzer emitted more diagnostics or certificates than allowed by sandbox limits.
    #[error("analyzer `{analyzer}` exceeded {kind} limit ({actual} > {limit})")]
    OutputLimitExceeded {
        /// Analyzer name.
        analyzer: String,
        /// `"diagnostics"` or `"certificates"`.
        kind: &'static str,
        /// Emitted item count.
        actual: usize,
        /// Maximum permitted count.
        limit: usize,
    },
    /// Analyzer emitted a diagnostic or `RepairEdit` with an out-of-bounds or overlapping span.
    #[error("analyzer `{analyzer}` emitted invalid repair span: {detail}")]
    InvalidRepairSpan {
        /// Analyzer name.
        analyzer: String,
        /// Concrete span validation error.
        detail: String,
    },
    /// Compact Rung-8 certificate failed independent `O(|C|)` `zed-verify` replay.
    #[error("analyzer `{analyzer}` Rung-8 certificate `{cert}` rejected by zed-verify: {detail}")]
    CertificateRejected {
        /// Analyzer name.
        analyzer: String,
        /// Certificate identifier.
        cert: String,
        /// Verifier rejection reason.
        detail: String,
    },
    /// Sandboxed Zed analyzer module failed to compile or execute cleanly.
    #[error("sandboxed Zed analyzer `{analyzer}` failed: {detail}")]
    ExecutionFailed {
        /// Analyzer name.
        analyzer: String,
        /// Concrete execution error.
        detail: String,
    },
}

/// Deterministic `@fuel` step meter enforcing bounded analyzer execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnalyzerFuelMeter {
    budget: u64,
    used: u64,
}

impl AnalyzerFuelMeter {
    /// Creates a new meter with `budget` deterministic steps.
    #[must_use]
    pub const fn new(budget: u64) -> Self {
        Self { budget, used: 0 }
    }
    /// Consumes `steps` from the remaining fuel budget, failing closed on exhaustion.
    ///
    /// # Errors
    /// Returns [`AnalyzerError::FuelExhausted`] when `used + steps > budget`.
    pub fn consume(&mut self, analyzer: &str, steps: u64) -> Result<(), AnalyzerError> {
        let next = self.used.saturating_add(steps);
        if next > self.budget {
            return Err(AnalyzerError::FuelExhausted {
                analyzer: analyzer.to_owned(),
                budget: self.budget,
            });
        }
        self.used = next;
        Ok(())
    }
    /// Returns total fuel steps consumed so far.
    #[must_use]
    pub const fn used(&self) -> u64 {
        self.used
    }
    /// Returns remaining fuel steps.
    #[must_use]
    pub const fn remaining(&self) -> u64 {
        self.budget.saturating_sub(self.used)
    }
}

/// Sandbox policy governing `@analyzer` execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnalyzerSandboxConfig {
    /// Maximum deterministic `@fuel` steps permitted per analyzer run.
    pub fuel_budget: u64,
    /// Maximum diagnostics accepted from one analyzer run.
    pub max_diagnostics: usize,
    /// Maximum Rung-8 certificates accepted from one analyzer run.
    pub max_certificates: usize,
}

impl Default for AnalyzerSandboxConfig {
    fn default() -> Self {
        Self {
            fuel_budget: DEFAULT_ANALYZER_FUEL,
            max_diagnostics: DEFAULT_MAX_ANALYZER_DIAGS,
            max_certificates: DEFAULT_MAX_ANALYZER_CERTS,
        }
    }
}

/// Metadata identifying an opt-in `@analyzer` plugin and its declared sandbox contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnalyzerSpec {
    /// Human-readable analyzer name (e.g. `"no-large-alloc"`).
    pub name: String,
    /// Content-addressed digest of the analyzer binary/module for caching.
    pub analyzer_hash: Digest,
    /// Requested runtime capabilities (sandbox rejects anything other than `PortCaps::default()`).
    pub requested_caps: PortCaps,
    /// Deterministic `@fuel` budget requested by this analyzer.
    pub fuel_budget: u64,
}

impl AnalyzerSpec {
    /// Builds a pure `PortCaps = []` analyzer spec with a deterministic content hash.
    #[must_use]
    pub fn pure(name: &str, version_tag: &[u8], fuel_budget: u64) -> Self {
        let name = name.to_owned();
        let mut h = Hasher::with_domain("zed.analyzer.spec.v1");
        h.write_str(&name);
        h.write_bytes(version_tag);
        h.write_u64(fuel_budget);
        Self {
            name,
            analyzer_hash: h.finish(),
            requested_caps: PortCaps::default(),
            fuel_budget,
        }
    }
}

/// Compact Rung-8 proof certificate emitted by an `@analyzer` and independently
/// verified in `O(|C|)` by `zed-verify`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rung8Certificate {
    /// 3-opcode Farkas / Gomory-Chvatal linear contradiction witness verified by `verify_farkas`.
    Farkas {
        /// Human-readable obligation name.
        name: String,
        /// Linear problem + 3-opcode Farkas certificate.
        witness: LinearWitness,
        /// When `true`, requires `FarkasConclusion::Infeasible`.
        require_infeasible: bool,
    },
    /// Sealed `ProofKernel` derivation independently replayed by `ProofKernel::verify`.
    ProofKernel {
        /// Human-readable obligation name.
        name: String,
        /// Target proposition to prove.
        proposition: ProofExpr,
        /// Compact proof term replayed by `zed-verify`.
        proof_term: ProofTerm,
    },
}

/// Summary of one Rung-8 certificate independently verified by `zed-verify`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedRung8Cert {
    /// Obligation name.
    pub name: String,
    /// Canonical verification digest produced by `zed-verify`.
    pub cert_digest: Digest,
    /// Concise verified conclusion tag (`"farkas:infeasible"`, `"farkas:entails"`, `"kernel:proved"`).
    pub verdict: &'static str,
}

/// Safe structured output returned by an [`AnalyzerPlugin`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AnalyzerOutput {
    /// Typed diagnostics with optional machine-applicable `RepairOption` menus.
    pub diagnostics: Vec<Diagnostic>,
    /// Compact Rung-8 certificates for independent `zed-verify` replay.
    pub certificates: Vec<Rung8Certificate>,
}

/// Opt-in sandboxed static analyzer plugin trait (`docs/TODO.md §10.3`).
pub trait AnalyzerPlugin {
    /// Returns the plugin's sandbox contract and content hash.
    fn spec(&self) -> &AnalyzerSpec;

    /// Inspects the immutable `libzed.meta/v1` IR view under deterministic `@fuel`.
    ///
    /// # Errors
    /// Returns [`AnalyzerError`] on fuel exhaustion or plugin failure.
    fn analyze(
        &self,
        view: &MetaIrView,
        fuel: &mut AnalyzerFuelMeter,
    ) -> Result<AnalyzerOutput, AnalyzerError>;
}

/// Verified outcome of executing one `@analyzer` plugin against a [`MetaIrView`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnalyzerRunReport {
    /// Analyzer name.
    pub analyzer: String,
    /// Cache key `(analyzer_hash, unit_interface_hash)`.
    pub cache_key: (Digest, Digest),
    /// `true` when served directly from [`AnalyzerCache`] without re-running the plugin.
    pub cache_hit: bool,
    /// Deterministic `@fuel` steps consumed (`0` on cache hit).
    pub fuel_used: u64,
    /// Validated diagnostics with machine-applicable repair edits.
    pub diagnostics: Vec<Diagnostic>,
    /// Independently `zed-verify`-checked Rung-8 certificates.
    pub verified_certs: Vec<VerifiedRung8Cert>,
}

/// Content-addressed `(analyzer_hash, unit_interface_hash)` cache for verified analyzer runs.
#[derive(Clone, Debug, Default)]
pub struct AnalyzerCache {
    entries: BTreeMap<(Digest, Digest), AnalyzerRunReport>,
}

impl AnalyzerCache {
    /// Creates an empty content-addressed analyzer cache.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    /// Returns the number of cached verified reports.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    /// Returns `true` when the cache contains no entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Independently verifies one compact [`Rung8Certificate`] in deterministic `O(|C|)` time via `zed-verify`.
///
/// # Errors
/// Returns [`AnalyzerError::CertificateRejected`] if `zed-verify` rejects the witness.
pub fn verify_rung8_certificate(
    analyzer: &str,
    cert: &Rung8Certificate,
) -> Result<VerifiedRung8Cert, AnalyzerError> {
    match cert {
        Rung8Certificate::Farkas {
            name,
            witness,
            require_infeasible,
        } => {
            let conclusion = verify_farkas(&witness.problem, &witness.cert).map_err(|err| {
                AnalyzerError::CertificateRejected {
                    analyzer: analyzer.to_owned(),
                    cert: name.clone(),
                    detail: err.to_string(),
                }
            })?;
            if *require_infeasible && conclusion != FarkasConclusion::Infeasible {
                return Err(AnalyzerError::CertificateRejected {
                    analyzer: analyzer.to_owned(),
                    cert: name.clone(),
                    detail: "expected infeasible contradiction witness".to_owned(),
                });
            }
            let verdict = match conclusion {
                FarkasConclusion::Infeasible => "farkas:infeasible",
                FarkasConclusion::EntailsGoal => "farkas:entails",
            };
            let mut h = Hasher::with_domain("zed.rung8.farkas.v1");
            h.write_str(name);
            h.write_str(verdict);
            h.write_u64(witness.cert.steps.len() as u64);
            Ok(VerifiedRung8Cert {
                name: name.clone(),
                cert_digest: h.finish(),
                verdict,
            })
        }
        Rung8Certificate::ProofKernel {
            name,
            proposition,
            proof_term,
        } => {
            let theorem = ProofKernel::verify(&LawContext::default(), proposition, proof_term)
                .map_err(|err| AnalyzerError::CertificateRejected {
                    analyzer: analyzer.to_owned(),
                    cert: name.clone(),
                    detail: err.to_string(),
                })?;
            Ok(VerifiedRung8Cert {
                name: name.clone(),
                cert_digest: theorem.digest(),
                verdict: "kernel:proved",
            })
        }
    }
}

/// Executes an [`AnalyzerPlugin`] inside the `PortCaps = []` sandbox with `@fuel` enforcement,
/// repair-span validation, independent `zed-verify` Rung-8 certificate replay, and caching.
///
/// # Errors
/// Returns [`AnalyzerError`] on non-empty `PortCaps`, zero/exhausted fuel, exceeded output caps,
/// invalid repair spans, or rejected Rung-8 certificates.
pub fn run_analyzer_plugin(
    plugin: &dyn AnalyzerPlugin,
    view: &MetaIrView,
    cfg: AnalyzerSandboxConfig,
    cache: Option<&mut AnalyzerCache>,
) -> Result<AnalyzerRunReport, AnalyzerError> {
    let spec = plugin.spec();
    if spec.requested_caps != PortCaps::default() {
        return Err(AnalyzerError::NonEmptyPortCaps {
            analyzer: spec.name.clone(),
            caps: Box::new(spec.requested_caps.clone()),
        });
    }
    let effective_fuel = spec.fuel_budget.min(cfg.fuel_budget);
    if effective_fuel == 0 {
        return Err(AnalyzerError::ZeroFuelBudget {
            analyzer: spec.name.clone(),
        });
    }
    let key = (spec.analyzer_hash, view.unit_interface_hash);
    if let Some(c) = cache.as_ref()
        && let Some(hit) = c.entries.get(&key)
    {
        let mut cached = hit.clone();
        cached.cache_hit = true;
        cached.fuel_used = 0;
        return Ok(cached);
    }
    let mut fuel = AnalyzerFuelMeter::new(effective_fuel);
    let output = plugin.analyze(view, &mut fuel)?;
    validate_analyzer_output(&spec.name, view, cfg, &output)?;
    let mut verified_certs = Vec::with_capacity(output.certificates.len());
    for cert in &output.certificates {
        verified_certs.push(verify_rung8_certificate(&spec.name, cert)?);
    }
    let report = AnalyzerRunReport {
        analyzer: spec.name.clone(),
        cache_key: key,
        cache_hit: false,
        fuel_used: fuel.used(),
        diagnostics: output.diagnostics,
        verified_certs,
    };
    if let Some(c) = cache {
        c.entries.insert(key, report.clone());
    }
    Ok(report)
}

/// Executes a compiled pure-Zed `@analyzer` unit inside the `PortCaps = []` JIT sandbox
/// and verifies zero leaked RC heap objects (`live_objects() == 0`).
///
/// # Errors
/// Returns [`AnalyzerError::ExecutionFailed`] if execution fails or leaks heap objects.
pub fn run_sandboxed_zed_analyzer(
    analyzer_name: &str,
    analyzer_unit: &CompiledUnit,
) -> Result<String, AnalyzerError> {
    let run_cfg = RunConfig {
        port_caps: PortCaps::default(),
        ..RunConfig::default()
    };
    let out =
        run_jit(analyzer_unit, &run_cfg, None).map_err(|err| AnalyzerError::ExecutionFailed {
            analyzer: analyzer_name.to_owned(),
            detail: err.to_string(),
        })?;
    if out.live_objects != 0 {
        return Err(AnalyzerError::ExecutionFailed {
            analyzer: analyzer_name.to_owned(),
            detail: format!("leaked {} RC heap object(s)", out.live_objects),
        });
    }
    Ok(out.surface)
}

/// Convenience helper constructing a typed analyzer [`Diagnostic`] with one machine-applicable
/// [`RepairOption`] edit.
#[must_use]
#[expect(
    clippy::too_many_arguments,
    reason = "flat diagnostic + repair builder"
)]
pub fn analyzer_diagnostic_with_repair(
    severity: Severity,
    code: &'static str,
    span: Span,
    headline: impl Into<String>,
    repair_span: Span,
    replacement: impl Into<String>,
    repair_desc: impl Into<String>,
    safety: RepairSafety,
) -> Diagnostic {
    let opt = RepairOption::single(repair_span, replacement, repair_desc).with_safety(safety);
    Diagnostic::new(severity, DiagCode(code), span, headline).with_repair(opt)
}
