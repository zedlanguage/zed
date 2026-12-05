//! Certified `O(V + E)` RVSDG formulation-convergence pass unifying equivalent
//! fixed-point parent-chain spellings (tail recursion, `loop { ... until }`,
//! counted `loop t { while t < par.len }`, and bounded indexed ancestor families
//! `anc[k in 0..=par.len]`) into byte-identical canonical optimized ZIR
//! (`design/06-03` Corpus `#27`, `0` `unsafe`).

mod analyze;
mod analyze_indexed;
mod analyze_lens;
mod analyze_loop;
mod analyze_loop_break;
mod analyze_parent;
mod analyze_safety;
mod analyze_tail;
mod cert;
mod emit;

pub use self::cert::{
    CONVERGE_CERT_TAG, ConvergeCert, ConvergeConfig, ConvergeError, ConvergeKind, ConvergeResult,
    ConvergeStats, ConvergeStep, R4ConvergedResult, compute_converge_cert_digest,
    verify_converge_cert,
};

use zed_intern::Interner;
use zed_zir::{ZirModule, alpha_hash_module, validate_module};

use crate::fuse::{PipelineOptConfig, optimize_module};
use crate::laws::OptLevel;
use crate::rec_fuse::{RecFuseConfig, optimize_rec_fuse};
use crate::reuse::{ReuseOptConfig, optimize_reuse};

use self::analyze::find_convergence_matches;
use self::emit::apply_convergence_matches;

/// Canonicalizes equivalent fixed-point walk formulations in `module` into a
/// single canonical RVSDG `Theta` plan in `O(V + E)` time and emits a
/// self-contained BLAKE3 [`ConvergeCert`].
///
/// Strictly idempotent: running a second pass on an already-converged module
/// applies zero rewrites and preserves the exact `alpha_hash_module` digest.
///
/// Scope note: `converge_module` and [`optimize_r4_converged`] are standalone
/// certified library passes exercised by convergence suites rather than enabled
/// inside `zed-driver`'s default `optimize_module` oracle pipeline.
pub fn converge_module(
    module: &ZirModule,
    interner: &Interner,
    config: &ConvergeConfig,
) -> Result<ConvergeResult, ConvergeError> {
    let initial = validate_module(module).and_then(|()| alpha_hash_module(module, interner))?;
    let matches = if config.opt_level == OptLevel::Fast {
        Vec::new()
    } else {
        find_convergence_matches(module, interner)
    };
    if matches.is_empty() {
        let cert_digest = compute_converge_cert_digest(initial, initial, &[]);
        return Ok(ConvergeResult {
            module: module.clone(),
            cert: ConvergeCert {
                initial,
                final_addr: initial,
                steps: Vec::new(),
                cert_digest,
            },
            stats: ConvergeStats::default(),
        });
    }

    let mut stats = ConvergeStats::default();
    let mut steps = Vec::with_capacity(matches.len());
    for m in &matches {
        stats.converged_funcs += 1;
        match m.kind {
            ConvergeKind::TailRecFixpoint => stats.from_tail_rec += 1,
            ConvergeKind::LoopUntilFixpoint => stats.from_loop_until += 1,
            ConvergeKind::LoopBreakFixpoint => stats.from_loop_break += 1,
            ConvergeKind::BoundedAncestorLoop => stats.from_bounded_loop += 1,
            ConvergeKind::BoundedAncestorIndexed => stats.from_bounded_indexed += 1,
        }
        steps.push(ConvergeStep {
            func_index: m.fid.0,
            step_callee: m.step_callee.0,
            kind: m.kind,
        });
    }

    let (out, final_addr) = apply_convergence_matches(module, &matches).and_then(|out| {
        alpha_hash_module(&out, interner)
            .map(|h| (out, h))
            .map_err(ConvergeError::from)
    })?;
    let cert_digest = compute_converge_cert_digest(initial, final_addr, &steps);
    let cert = ConvergeCert {
        initial,
        final_addr,
        steps,
        cert_digest,
    };
    if config.verify_after {
        verify_converge_cert(module, &out, &cert, interner)?;
    }
    Ok(ConvergeResult {
        module: out,
        cert,
        stats,
    })
}

/// Runs the complete R4 ZIR optimization pipeline (`optimize_module` ->
/// `optimize_rec_fuse` -> `converge_module` -> `optimize_reuse`), yielding
/// byte-identical canonical optimized ZIR and identical Perceus alias/reuse
/// plans across equivalent surface spellings.
pub fn optimize_r4_converged(
    module: &ZirModule,
    interner: &Interner,
    opt_cfg: &PipelineOptConfig,
    rec_cfg: &RecFuseConfig,
    reuse_cfg: &ReuseOptConfig,
    conv_cfg: &ConvergeConfig,
) -> Result<R4ConvergedResult, ConvergeError> {
    let (laws_and_fuse, rec_fuse, converge, reuse) = optimize_module(module, interner, opt_cfg)
        .map_err(ConvergeError::from)
        .and_then(|laf| {
            optimize_rec_fuse(&laf.module, interner, rec_cfg)
                .map_err(ConvergeError::from)
                .and_then(|rf| {
                    converge_module(&rf.module, interner, conv_cfg).and_then(|cv| {
                        optimize_reuse(&cv.module, interner, reuse_cfg)
                            .map(|ru| (laf, rf, cv, ru))
                            .map_err(ConvergeError::from)
                    })
                })
        })?;
    let canonical_digest = reuse.cert.after_digest;
    let out_mod = reuse.module.clone();
    Ok(R4ConvergedResult {
        module: out_mod,
        canonical_digest,
        laws_and_fuse,
        rec_fuse,
        reuse,
        converge,
    })
}
