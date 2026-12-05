//! Configuration, typed errors, BLAKE3 convergence certificates, and independent
//! fail-closed certificate verifier for [`crate::converge`] (`0` `unsafe`).

use thiserror::Error;
use zed_ds::Id;
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_zir::{
    ZirError, ZirModule, alpha_hash_module, plan_module_rc, validate_module, verify_rc_balance,
};

use super::analyze::find_convergence_matches;
use super::emit::apply_convergence_matches;
use crate::laws::OptLevel;
use crate::{
    OptError, PipelineOptResult, RecFuseError, RecFuseResult, ReuseOptError, ReuseOptResult,
};

/// Domain tag mixed into every [`ConvergeCert`] BLAKE3 commitment.
pub const CONVERGE_CERT_TAG: u8 = 0xC7;

/// Surface formulation recognized and unified into canonical fixpoint `Theta` ZIR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConvergeKind {
    /// Tail-recursive fixed-point walk (`if step(env..., v) == v { v } else { self(env..., step) }`).
    TailRecFixpoint = 1,
    /// Fixpoint generation loop (`loop { initial cur = v; cur' = step(env..., cur); until cur' == cur; }.cur`).
    LoopUntilFixpoint = 2,
    /// Counted parent-chain loop (`loop t { while t < par.len; initial cur = v; cur' = up(par, cur); }.cur`).
    BoundedAncestorLoop = 3,
    /// Bounded indexed ancestor family (`anc[k in 1..=par.len] = up(par, anc[k - 1]) with anc[0] = v; anc[par.len]`).
    BoundedAncestorIndexed = 4,
    /// Break-guarded fixpoint loop (`loop { initial cur = v; p = step(env..., cur); if p == cur { break; }; cur' = p; }.cur`).
    LoopBreakFixpoint = 5,
}

/// Configuration for [`crate::converge::converge_module`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConvergeConfig {
    /// Optimization level (`OptLevel::Fast` skips structural convergence rewrites).
    pub opt_level: OptLevel,
    /// Independently runs `validate_module`, `verify_rc_balance`, and `verify_converge_cert`.
    pub verify_after: bool,
}

impl ConvergeConfig {
    /// Release configuration enabling full fixpoint convergence and verification.
    #[must_use]
    pub const fn release() -> Self {
        Self {
            opt_level: OptLevel::Release,
            verify_after: true,
        }
    }

    /// Debug configuration preserving source IR structure while validating input.
    #[must_use]
    pub const fn debug() -> Self {
        Self {
            opt_level: OptLevel::Fast,
            verify_after: true,
        }
    }
}

impl Default for ConvergeConfig {
    fn default() -> Self {
        Self::release()
    }
}

/// Record of one function canonicalized during [`crate::converge::converge_module`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConvergeStep {
    /// Canonicalized function index in `ZirModule::funcs`.
    pub func_index: u32,
    /// Pure step-helper callee index invoked on each fixpoint iteration.
    pub step_callee: u32,
    /// Original formulation kind unified into the canonical fixpoint `Theta`.
    pub kind: ConvergeKind,
}

/// Self-contained BLAKE3 certificate committing a [`crate::converge::converge_module`]
/// transformation from `initial` to `final_addr`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ConvergeCert {
    /// α-invariant BLAKE3 hash of the input module before convergence.
    pub initial: Digest,
    /// α-invariant BLAKE3 hash of the output module after convergence.
    pub final_addr: Digest,
    /// Ordered canonicalized function records.
    pub steps: Vec<ConvergeStep>,
    /// Domain-separated `Domain::Cert` BLAKE3 commitment over `(initial, final_addr, steps)`.
    pub cert_digest: Digest,
}

/// Summary metrics emitted by [`crate::converge::converge_module`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ConvergeStats {
    /// Total functions canonicalized to the unified fixpoint `Theta` form.
    pub converged_funcs: usize,
    /// Functions canonicalized from tail-recursive fixed-point spelling.
    pub from_tail_rec: usize,
    /// Functions canonicalized from fixpoint `loop { ... until }` spelling.
    pub from_loop_until: usize,
    /// Functions canonicalized from break-guarded fixpoint `loop { if p == cur { break; } }` spelling.
    pub from_loop_break: usize,
    /// Functions canonicalized from counted parent-chain `loop t { while t < par.len }` spelling.
    pub from_bounded_loop: usize,
    /// Functions canonicalized from bounded indexed ancestor family `anc[k in 0..=par.len]`.
    pub from_bounded_indexed: usize,
}

/// Output bundle returned by [`crate::converge::converge_module`].
#[derive(Clone, Debug)]
pub struct ConvergeResult {
    /// Canonicalized, validated, RC-balanced [`ZirModule`].
    pub module: ZirModule,
    /// Self-contained BLAKE3 convergence certificate.
    pub cert: ConvergeCert,
    /// Per-formulation canonicalization counters.
    pub stats: ConvergeStats,
}

/// Full R4 optimization pipeline output returned by [`crate::converge::optimize_r4_converged`].
#[derive(Clone, Debug)]
pub struct R4ConvergedResult {
    /// Final converged optimized [`ZirModule`].
    pub module: ZirModule,
    /// Canonical α-invariant BLAKE3 digest of `module`.
    pub canonical_digest: Digest,
    /// Stage 1: R3 28-law + Weld fusion result.
    pub laws_and_fuse: PipelineOptResult,
    /// Stage 2: R4 recursive fusion result.
    pub rec_fuse: RecFuseResult,
    /// Stage 3: R4 reuse / TRMC / FrameCallable result.
    pub reuse: ReuseOptResult,
    /// Stage 4: R4 fixpoint formulation convergence result.
    pub converge: ConvergeResult,
}

/// Typed fail-closed errors returned by [`crate::converge`] passes and verifiers.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ConvergeError {
    /// ZIR failed structural validation or hashing.
    #[error("invalid ZIR during convergence: {0}")]
    InvalidZir(#[from] ZirError),
    /// Perceus RC planning or balance verification failed on the converged ZIR.
    #[error("Perceus RC verification failed after convergence: {0}")]
    RcPlan(#[from] zed_zir::RcPlanError),
    /// Certificate commitment or signature check failed.
    #[error("convergence certificate mismatch: {reason}")]
    CertMismatch {
        /// Specific verification check that failed.
        reason: &'static str,
    },
    /// Upstream R3 laws/fusion pass failed inside [`crate::converge::optimize_r4_converged`].
    #[error("upstream R3 optimization failed: {0}")]
    Opt(#[from] OptError),
    /// Upstream R4 recursive fusion pass failed.
    #[error("upstream R4 recursive fusion failed: {0}")]
    RecFuse(#[from] RecFuseError),
    /// Upstream R4 reuse optimization pass failed.
    #[error("upstream R4 reuse optimization failed: {0}")]
    Reuse(#[from] ReuseOptError),
}

/// Computes the deterministic `Domain::Cert` BLAKE3 commitment for a [`ConvergeCert`].
#[must_use]
pub fn compute_converge_cert_digest(
    initial: Digest,
    final_addr: Digest,
    steps: &[ConvergeStep],
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(CONVERGE_CERT_TAG);
    h.write_digest(initial);
    h.write_digest(final_addr);
    h.write_u64(steps.len() as u64);
    for s in steps {
        h.write_u32(s.func_index);
        h.write_u32(s.step_callee);
        h.write_tag(s.kind as u8);
    }
    h.finish()
}

/// Independently validates `cert` against `(before, after)`, checking ZIR
/// structural validity, BLAKE3 endpoint hashes, certificate digest integrity,
/// function signature preservation, and full Perceus RC balance on `after`.
pub fn verify_converge_cert(
    before: &ZirModule,
    after: &ZirModule,
    cert: &ConvergeCert,
    interner: &Interner,
) -> Result<(), ConvergeError> {
    validate_module(before)?;
    validate_module(after)?;
    let before_h = alpha_hash_module(before, interner)?;
    let after_h = alpha_hash_module(after, interner)?;
    if before_h != cert.initial {
        return Err(ConvergeError::CertMismatch {
            reason: "initial module digest mismatch",
        });
    }
    if after_h != cert.final_addr {
        return Err(ConvergeError::CertMismatch {
            reason: "final module digest mismatch",
        });
    }
    if cert.steps.is_empty() && before_h != after_h {
        return Err(ConvergeError::CertMismatch {
            reason: "module digest changed with zero recorded convergence steps",
        });
    }
    let want_digest = compute_converge_cert_digest(cert.initial, cert.final_addr, &cert.steps);
    if want_digest != cert.cert_digest {
        return Err(ConvergeError::CertMismatch {
            reason: "certificate BLAKE3 digest mismatch",
        });
    }
    verify_signatures_preserved(before, after)?;
    verify_steps_replay(before, after_h, &cert.steps, interner)?;
    let rc = plan_module_rc(after)?;
    verify_rc_balance(after, &rc)?;
    Ok(())
}

fn verify_steps_replay(
    before: &ZirModule,
    after_h: Digest,
    steps: &[ConvergeStep],
    interner: &Interner,
) -> Result<(), ConvergeError> {
    let fn_count = before.funcs.len();
    for s in steps {
        if (s.func_index as usize) >= fn_count || (s.step_callee as usize) >= fn_count {
            return Err(ConvergeError::CertMismatch {
                reason: "step function or callee index out of bounds",
            });
        }
        if s.func_index == s.step_callee {
            return Err(ConvergeError::CertMismatch {
                reason: "step callee cannot equal converged function",
            });
        }
    }
    if steps.is_empty() {
        return Ok(());
    }
    let matches = find_convergence_matches(before, interner);
    let mut by_func: FastHashMap<u32, usize> = FastHashMap::default();
    for (idx, m) in matches.iter().enumerate() {
        by_func.insert(m.fid.0, idx);
    }
    let mut seen: FastHashSet<u32> = FastHashSet::default();
    let mut replay_matches = Vec::with_capacity(steps.len());
    for s in steps {
        if !seen.insert(s.func_index) {
            return Err(ConvergeError::CertMismatch {
                reason: "duplicate convergence step for same function",
            });
        }
        let Some(&idx) = by_func.get(&s.func_index) else {
            return Err(ConvergeError::CertMismatch {
                reason: "recorded convergence step not independently justified on input ZIR",
            });
        };
        let found = &matches[idx];
        if found.step_callee.0 != s.step_callee || found.kind != s.kind {
            return Err(ConvergeError::CertMismatch {
                reason: "recorded convergence step callee or kind mismatch",
            });
        }
        replay_matches.push(found.clone());
    }
    let replayed = apply_convergence_matches(before, &replay_matches)?;
    let replayed_h = alpha_hash_module(&replayed, interner)?;
    if replayed_h != after_h {
        return Err(ConvergeError::CertMismatch {
            reason: "independent convergence replay digest mismatch",
        });
    }
    Ok(())
}

fn verify_signatures_preserved(before: &ZirModule, after: &ZirModule) -> Result<(), ConvergeError> {
    if before.funcs.len() != after.funcs.len() || before.entry != after.entry {
        return Err(ConvergeError::CertMismatch {
            reason: "function table or entry mismatch",
        });
    }
    for (fid, bf) in before.funcs.iter_enumerated() {
        let ok = after.funcs.get(fid).is_some_and(|af| {
            bf.exported == af.exported
                && before
                    .regions
                    .get(bf.body)
                    .zip(after.regions.get(af.body))
                    .is_some_and(|(br, ar)| {
                        br.params.len() == ar.params.len()
                            && br.results.len() == ar.results.len()
                            && br
                                .params
                                .iter()
                                .zip(ar.params.iter())
                                .all(|(&bp, &ap)| same_val_type(before, bp, after, ap))
                            && br
                                .results
                                .iter()
                                .zip(ar.results.iter())
                                .all(|(&bv, &av)| same_val_type(before, bv, after, av))
                    })
        });
        if !ok {
            return Err(ConvergeError::CertMismatch {
                reason: "function signature mismatch after convergence",
            });
        }
    }
    Ok(())
}

fn same_val_type(a: &ZirModule, va: zed_zir::ValueId, b: &ZirModule, vb: zed_zir::ValueId) -> bool {
    a.edge_facts.get(va.index()).map(|f| &f.ty) == b.edge_facts.get(vb.index()).map(|f| &f.ty)
}
