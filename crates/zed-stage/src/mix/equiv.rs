//! Proof-backed semantic equivalence verification (`verify_mix_equivalence`,
//! `verify_source_rewrite_equivalence`) for `zedc rewrite --verify-equiv`
//! (`R7-01/mix-eval`, `design/05-02 §4`, `design/06-01`).
//!
//! Strictly fail-closed: certifies equivalence ONLY when functions agree by:
//! 1. α-invariant ZIR hash identity (`AlphaIdentical`),
//! 2. Canonical post-`mix` residual α-hash identity (`ResidualAlphaIdentical`), or
//! 3. Exhaustive finite-domain metered kernel evaluation (`ExhaustiveDomainVerified`).
//!
//! Rejects every other case with a structured [`EquivalenceMismatch`] witness.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_span::FileId;
use zed_zir::hash::alpha_hash_funcs;
use zed_zir::{ConstVal, FuncId, ZirModule, validate_module};

use crate::StageLimits;
use crate::bta::{BtaSeeds, extract_staged_bta_seeds};
use crate::memo::MixResidualCache;
use crate::mix::equiv_domain::{
    build_probe_inputs, check_signatures, enumerate_exact_finite_domain, first_diverging_val,
    is_pure_func_tree, match_module_funcs_with_policy, project_func_level_seeds,
};
use crate::mix::eval_zir::eval_zir_func_results_metered;
use crate::mix::{MixConfig, mix_module};
use crate::pipeline::compile_unit_interleaved;

pub use crate::mix::equiv_domain::format_const_witness;
pub use crate::mix::rewrite::{RewritePlan, apply_structural_rewrite};

/// Explicit BLAKE3 domain-separation tag for [`EquivalenceCert::cert_digest`].
pub const DOM_EQUIV_CERT: u8 = 0x7C;

/// Default maximum Cartesian product cardinality for exhaustive finite-domain certification.
pub const DEFAULT_MAX_EXHAUSTIVE_DOMAIN: usize = 64;

/// Configuration governing proof-backed equivalence verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivConfig {
    /// Explicit resource bounds `(W, M)` for `mix` and metered kernel evaluation.
    pub limits: StageLimits,
    /// Maximum finite-domain product cardinality certified by exhaustive evaluation.
    pub max_exhaustive_domain: usize,
    /// Deterministic integer probe values used to find concrete counterexample witnesses.
    pub probe_ints: Vec<i64>,
}

impl Default for EquivConfig {
    fn default() -> Self {
        Self {
            limits: StageLimits::default(),
            max_exhaustive_domain: DEFAULT_MAX_EXHAUSTIVE_DOMAIN,
            probe_ints: vec![0, 1, -1, 2, -3, 7, 42],
        }
    }
}

/// Certification tier proving two function versions semantically equivalent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EquivStatus {
    /// Raw `PreSpecZir` α-invariant hashes match identically.
    AlphaIdentical,
    /// Post-`mix` canonical residual ZIR α-invariant hashes match identically.
    ResidualAlphaIdentical,
    /// Every input tuple in the exact finite parameter domain evaluated bit-identically.
    ExhaustiveDomainVerified {
        /// Total finite-domain input points exhaustively verified.
        points_checked: usize,
    },
}

/// Per-function equivalence certification entry inside [`EquivalenceCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuncEquivProof {
    /// Function name.
    pub func_name: String,
    /// Certification method that proved equivalence.
    pub status: EquivStatus,
    /// Post-`mix` canonical α-hash of the `before` function.
    pub before_residual_hash: Digest,
    /// Post-`mix` canonical α-hash of the `after` function.
    pub after_residual_hash: Digest,
}

/// Canonical proof certificate produced when equivalence verification succeeds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivalenceCert {
    /// Per-function equivalence proofs in deterministic sorted function-name order.
    pub proofs: Vec<FuncEquivProof>,
    /// Canonical domain-separated BLAKE3 digest over all certified function proofs.
    pub cert_digest: Digest,
}

/// Structured fail-closed mismatch or refusal returned by equivalence verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum EquivalenceMismatch {
    /// Compilation or ZIR validation failed on `before` or `after`.
    #[error("equivalence verification failed during {side} compilation: {reason}")]
    CompilationFailed {
        /// `"before"` or `"after"`.
        side: &'static str,
        /// Concrete diagnostic reason.
        reason: String,
    },
    /// Required function is missing from one side of the rewrite.
    #[error("function `{func_name}` missing on `{missing_side}` side")]
    MissingFunction {
        /// Function name.
        func_name: String,
        /// `"before"` or `"after"`.
        missing_side: &'static str,
    },
    /// Function parameter or result signature changed incompatibly.
    #[error("signature mismatch on `{func_name}`: {reason}")]
    SignatureMismatch {
        /// Function name.
        func_name: String,
        /// Signature difference summary.
        reason: String,
    },
    /// Concrete semantic counterexample proving `before(inputs) != after(inputs)`.
    #[error(
        "semantic counterexample in `{func_name}` on inputs {inputs:?}: before={before_val:?}, after={after_val:?}"
    )]
    ValueDivergence {
        /// Diverging function name.
        func_name: String,
        /// Concrete input tuple witnessing divergence.
        inputs: Vec<ConstVal>,
        /// Result evaluated from `before`.
        before_val: ConstVal,
        /// Result evaluated from `after`.
        after_val: ConstVal,
    },
    /// Residual graphs differ and could not be exhaustively certified (fail closed).
    #[error("could not certify equivalence of `{func_name}`: {reason}")]
    UncertifiableDivergence {
        /// Function name.
        func_name: String,
        /// Post-`mix` hash of `before`.
        before_hash: Digest,
        /// Post-`mix` hash of `after`.
        after_hash: Digest,
        /// Concrete fail-closed refusal explanation.
        reason: String,
    },
}

/// Certifies semantic equivalence between `before` and `after` ZIR modules
/// (optionally restricted to `scope_func`), failing closed on any divergence.
pub fn verify_mix_equivalence(
    before: &ZirModule,
    after: &ZirModule,
    scope_func: Option<&str>,
    interner: &mut Interner,
    config: EquivConfig,
) -> Result<EquivalenceCert, EquivalenceMismatch> {
    let default_seeds = BtaSeeds::default();
    verify_mix_equivalence_with_seeds(
        before,
        &default_seeds,
        after,
        &default_seeds,
        scope_func,
        false,
        None,
        interner,
        config,
    )
}

/// Certifies semantic equivalence of a runtime `compile` residual `after`
/// against `before` under `before_seeds` and `mix_cfg`, permitting non-exported
/// synthesized `__mix_*` clones while preserving fail-closed signature checks.
pub(crate) fn verify_rt_projection_equivalence(
    before: &ZirModule,
    before_seeds: &BtaSeeds,
    after: &ZirModule,
    mix_cfg: MixConfig,
    interner: &mut Interner,
    config: EquivConfig,
) -> Result<EquivalenceCert, EquivalenceMismatch> {
    let after_seeds = project_func_level_seeds(before, before_seeds, after, interner);
    verify_mix_equivalence_with_seeds(
        before,
        before_seeds,
        after,
        &after_seeds,
        None,
        true,
        Some(mix_cfg),
        interner,
        config,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "equivalence verification takes both modules, seeds, optional scope, clone policy, mix config, interner, and config"
)]
fn verify_mix_equivalence_with_seeds(
    before: &ZirModule,
    before_seeds: &BtaSeeds,
    after: &ZirModule,
    after_seeds: &BtaSeeds,
    scope_func: Option<&str>,
    allow_mix_clones: bool,
    rt_before_mix_cfg: Option<MixConfig>,
    interner: &mut Interner,
    config: EquivConfig,
) -> Result<EquivalenceCert, EquivalenceMismatch> {
    let before_cfg = rt_before_mix_cfg
        .unwrap_or_else(|| MixConfig::default().with_limits(config.limits))
        .with_limits(config.limits);
    let after_cfg = if rt_before_mix_cfg.is_some() {
        None
    } else {
        Some(MixConfig::default().with_limits(config.limits))
    };
    let sb = prepare_side("before", before, before_seeds, Some(before_cfg), interner)?;
    let sa = prepare_side("after", after, after_seeds, after_cfg, interner)?;

    let pairs =
        match_module_funcs_with_policy(before, after, scope_func, allow_mix_clones, interner)?;
    let mut proofs = Vec::with_capacity(pairs.len());
    for (name, bf, af) in pairs {
        check_signatures(&name, before, before_seeds, bf, after, after_seeds, af)?;
        let bf_res = sb.remap(bf);
        let af_res = sa.remap(af);
        let bh = bf_res
            .and_then(|f| sb.res_hashes.get(f).copied())
            .or_else(|| sb.raw.get(bf).copied())
            .unwrap_or(Digest::ZERO);
        let ah = af_res
            .and_then(|f| sa.res_hashes.get(f).copied())
            .or_else(|| sa.raw.get(af).copied())
            .unwrap_or(Digest::ZERO);
        let status = if sb.raw.get(bf) == sa.raw.get(af) {
            EquivStatus::AlphaIdentical
        } else if bh == ah {
            EquivStatus::ResidualAlphaIdentical
        } else {
            let (b_mod, b_fid) = bf_res.map_or((before, bf), |f| (&sb.residual, f));
            let (a_mod, a_fid) = af_res.map_or((after, af), |f| (&sa.residual, f));
            verify_by_domain_or_counterexample(
                &name, b_mod, b_fid, a_mod, a_fid, bh, ah, interner, &config,
            )?
        };
        proofs.push(FuncEquivProof {
            func_name: name,
            status,
            before_residual_hash: bh,
            after_residual_hash: ah,
        });
    }
    proofs.sort_by(|x, y| x.func_name.cmp(&y.func_name));
    let cert_digest = compute_cert_digest(&proofs);
    Ok(EquivalenceCert {
        proofs,
        cert_digest,
    })
}

struct PreparedSide {
    raw: zed_ds::DenseMap<FuncId, Digest>,
    residual: ZirModule,
    res_hashes: zed_ds::DenseMap<FuncId, Digest>,
    func_remap: Option<Vec<Option<FuncId>>>,
}

impl PreparedSide {
    fn remap(&self, fid: FuncId) -> Option<FuncId> {
        match &self.func_remap {
            Some(map) => map.get(fid.0 as usize).copied().flatten(),
            None => Some(fid),
        }
    }
}

fn compile_err(side: &'static str, reason: impl std::fmt::Display) -> EquivalenceMismatch {
    EquivalenceMismatch::CompilationFailed {
        side,
        reason: reason.to_string(),
    }
}

fn prepare_side(
    side: &'static str,
    module: &ZirModule,
    seeds: &BtaSeeds,
    mix_cfg: Option<MixConfig>,
    interner: &mut Interner,
) -> Result<PreparedSide, EquivalenceMismatch> {
    if let Err(e) = validate_module(module) {
        return Err(compile_err(side, e));
    }
    let raw = match alpha_hash_funcs(module, interner) {
        Ok(r) => r,
        Err(e) => return Err(compile_err(side, e)),
    };
    let Some(mc) = mix_cfg else {
        return Ok(PreparedSide {
            res_hashes: raw.clone(),
            raw,
            residual: module.clone(),
            func_remap: None,
        });
    };
    let mut cache = MixResidualCache::with_limits(mc.limits);
    let mixed = match mix_module(module, seeds, interner, mc, &mut cache) {
        Ok(m) => m,
        Err(e) => return Err(compile_err(side, e)),
    };
    let res_hashes = match alpha_hash_funcs(&mixed.residual.residual_module, interner) {
        Ok(h) => h,
        Err(e) => return Err(compile_err(side, e)),
    };
    Ok(PreparedSide {
        raw,
        residual: mixed.residual.residual_module,
        res_hashes,
        func_remap: Some(mixed.residual.tree_shake_stats.func_remap),
    })
}

/// Compiles `before_src` and `after_src` via the full interleaved frontend and
/// verifies semantic equivalence under [`verify_mix_equivalence`].
pub fn verify_source_rewrite_equivalence(
    before_src: &str,
    after_src: &str,
    scope_func: Option<&str>,
    interner: &mut Interner,
    config: EquivConfig,
) -> Result<EquivalenceCert, EquivalenceMismatch> {
    let before_unit = match compile_unit_interleaved(FileId(0), before_src, interner, config.limits)
    {
        Ok(u) => u,
        Err(e) => return Err(compile_err("before", e)),
    };
    let before_mod = extract_checked_module(&before_unit, "before")?;
    let before_seeds = extract_staged_bta_seeds(&before_unit, interner);

    let after_unit = match compile_unit_interleaved(FileId(1), after_src, interner, config.limits) {
        Ok(u) => u,
        Err(e) => return Err(compile_err("after", e)),
    };
    let after_mod = extract_checked_module(&after_unit, "after")?;
    let after_seeds = extract_staged_bta_seeds(&after_unit, interner);

    verify_mix_equivalence_with_seeds(
        before_mod,
        &before_seeds,
        after_mod,
        &after_seeds,
        scope_func,
        false,
        None,
        interner,
        config,
    )
}

fn extract_checked_module<'a>(
    unit: &'a crate::StagedUnit,
    side: &'static str,
) -> Result<&'a ZirModule, EquivalenceMismatch> {
    if !unit.parsed.errors.is_empty() {
        return Err(compile_err(
            side,
            format!("{} parse error(s)", unit.parsed.errors.len()),
        ));
    }
    if !unit.resolved.errors.is_empty() {
        return Err(compile_err(
            side,
            format!("{} resolve error(s)", unit.resolved.errors.len()),
        ));
    }
    if unit.typed.has_errors() {
        return Err(compile_err(side, "type check failed"));
    }
    if let Some(elab) = unit.elaborated.as_ref() {
        Ok(&elab.module)
    } else {
        Err(compile_err(side, "missing elaborated ZIR module"))
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "domain equivalence check requires function name, both modules, func ids, hashes, interner, and config"
)]
fn verify_by_domain_or_counterexample(
    name: &str,
    before: &ZirModule,
    bf: FuncId,
    after: &ZirModule,
    af: FuncId,
    before_hash: Digest,
    after_hash: Digest,
    interner: &mut Interner,
    config: &EquivConfig,
) -> Result<EquivStatus, EquivalenceMismatch> {
    if !is_pure_func_tree(before, bf) || !is_pure_func_tree(after, af) {
        return Err(EquivalenceMismatch::UncertifiableDivergence {
            func_name: name.to_owned(),
            before_hash,
            after_hash,
            reason: "effectful/port-calling function residuals differ".to_owned(),
        });
    }
    if let Some(domain_points) = enumerate_exact_finite_domain(before, bf, interner, config) {
        for pts in &domain_points {
            let bv = eval_zir_func_results_metered(before, bf, pts, interner, config.limits);
            let av = eval_zir_func_results_metered(after, af, pts, interner, config.limits);
            match (bv, av) {
                (Ok(b), Ok(a)) if b == a => {}
                (Ok(b), Ok(a)) => {
                    let (before_val, after_val) = first_diverging_val(&b, &a);
                    return Err(EquivalenceMismatch::ValueDivergence {
                        func_name: name.to_owned(),
                        inputs: pts.clone(),
                        before_val,
                        after_val,
                    });
                }
                (Err(stop), _) | (_, Err(stop)) => {
                    return Err(EquivalenceMismatch::UncertifiableDivergence {
                        func_name: name.to_owned(),
                        before_hash,
                        after_hash,
                        reason: format!("metered kernel evaluation stopped ({stop:?})"),
                    });
                }
            }
        }
        return Ok(EquivStatus::ExhaustiveDomainVerified {
            points_checked: domain_points.len(),
        });
    }

    for pts in build_probe_inputs(before, bf, config) {
        if let (Ok(b), Ok(a)) = (
            eval_zir_func_results_metered(before, bf, &pts, interner, config.limits),
            eval_zir_func_results_metered(after, af, &pts, interner, config.limits),
        ) && b != a
        {
            let (before_val, after_val) = first_diverging_val(&b, &a);
            return Err(EquivalenceMismatch::ValueDivergence {
                func_name: name.to_owned(),
                inputs: pts,
                before_val,
                after_val,
            });
        }
    }
    Err(EquivalenceMismatch::UncertifiableDivergence {
        func_name: name.to_owned(),
        before_hash,
        after_hash,
        reason: "post-mix residual ZIR differs over unbounded domain".to_owned(),
    })
}

fn compute_cert_digest(proofs: &[FuncEquivProof]) -> Digest {
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(DOM_EQUIV_CERT);
    h.write_u64(proofs.len() as u64);
    for p in proofs {
        h.write_str(&p.func_name);
        match p.status {
            EquivStatus::AlphaIdentical => h.write_tag(1),
            EquivStatus::ResidualAlphaIdentical => h.write_tag(2),
            EquivStatus::ExhaustiveDomainVerified { points_checked } => {
                h.write_tag(3);
                h.write_u64(points_checked as u64);
            }
        }
        h.write_digest(p.before_residual_hash);
        h.write_digest(p.after_residual_hash);
    }
    h.finish()
}
