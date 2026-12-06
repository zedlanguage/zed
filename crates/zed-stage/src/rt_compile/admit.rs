//! Fail-closed admission error types and validation for runtime `compile`
//! Futamura projections (`R7-01/rt-compile`, `design/05-02 §3.2, §3.6, §3.7`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{FuncId, NodeKind, ZirModule};

use crate::StageError;
use crate::bta::BtaSeeds;
use crate::mix::{EquivalenceMismatch, MixError};
use crate::rt_compile::policy::{CompileCapabilityGrant, InputTaint, RtCompileConfig, StaticInput};
use crate::spec::SpecArg;

/// Explicit BLAKE3 domain-separation tag for canonical [`BtaSeeds`] digests.
pub const DOM_RT_COMPILE_SEEDS: &[u8] = b"zed.stage.rt_compile.seeds.v1";

/// Fail-closed admission refusals for runtime `compile` (NEVER silently fallback).
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RtCompileRefusal {
    /// Caller did not supply a valid [`CompileCapabilityGrant`].
    #[error("runtime `compile` refused: missing compiler capability grant")]
    MissingCompilerCapability,
    /// Supplied [`CompileCapabilityGrant`] has been revoked.
    #[error("runtime `compile` refused: compiler capability grant #{grant_id} was revoked")]
    RevokedCompilerCapability {
        /// Identifier of the revoked grant.
        grant_id: u64,
    },
    /// Requested `StageLimits(W, M)` exceeded the capability grant ceiling.
    #[error(
        "runtime `compile` refused: requested limits (W={requested_work}, M={requested_mem}) exceed grant (W={granted_work}, M={granted_mem})"
    )]
    CapabilityLimitsExceeded {
        /// Requested work limit.
        requested_work: u64,
        /// Granted work ceiling.
        granted_work: u64,
        /// Requested memory limit.
        requested_mem: usize,
        /// Granted memory ceiling.
        granted_mem: usize,
    },
    /// Capability grant does not authorize 2nd/3rd Futamura self-application.
    #[error("runtime `compile` refused: Futamura self-application not granted")]
    SelfApplicationNotGranted,
    /// An `#untrusted` static input or ZIR source was passed without sanitization.
    #[error("runtime `compile` refused: #untrusted input at {index:?} requires sanitization")]
    TaintedStaticInput {
        /// Parameter index of the tainted static input, or `None` for the ZIR source itself.
        index: Option<usize>,
    },
    /// A `#secret` / `@cryptosafe` input was passed for static specialization.
    #[error("runtime `compile` refused: #secret/@cryptosafe input at {index:?} is forbidden")]
    SecretInputForbidden {
        /// Parameter index of the secret static input, or `None` for the ZIR source / `@cryptosafe` target.
        index: Option<usize>,
    },
    /// Target specification failed validation.
    #[error("runtime `compile` refused: invalid target ({reason})")]
    InvalidTarget {
        /// Concrete validation failure description.
        reason: String,
    },
    /// Explicit `StageLimits(W, M)` had a zero work or memory bound.
    #[error(
        "runtime `compile` refused: StageLimits must be non-zero (W={work_limit}, M={mem_limit_bytes})"
    )]
    InvalidLimits {
        /// Supplied work bound.
        work_limit: u64,
        /// Supplied memory bound.
        mem_limit_bytes: usize,
    },
    /// Static input slice exceeded target function arity.
    #[error("runtime `compile` refused: got {got} static inputs for function taking {expected}")]
    StaticArgArityMismatch {
        /// Expected parameter count of the target function.
        expected: usize,
        /// Supplied static input slice length.
        got: usize,
    },
    /// Cache capacity bounds were invalid (`0` entries or `0` bytes).
    #[error(
        "runtime `compile` cache refused: invalid bounds (max_entries={max_entries}, max_bytes={max_bytes})"
    )]
    InvalidCacheBounds {
        /// Supplied entry cap.
        max_entries: usize,
        /// Supplied byte cap.
        max_bytes: usize,
    },
}

/// Top-level fail-closed error returned by runtime `compile` projection APIs.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RtCompileError {
    /// Fail-closed security, capability, taint, target, or arity refusal.
    #[error(transparent)]
    Refused(#[from] RtCompileRefusal),
    /// Underlying ZIR validation, RC verification, or `StageLimits` error.
    #[error(transparent)]
    Stage(#[from] StageError),
    /// Underlying direct partial evaluation (`mix`) or BTA error.
    #[error(transparent)]
    Mix(#[from] MixError),
    /// Proof-backed equivalence certification failed.
    #[error("runtime `compile` equivalence certification failed: {0}")]
    EquivalenceFailed(#[from] EquivalenceMismatch),
}

/// Resolves per-parameter effective security taint for `fid` in `pre_spec`
/// combining `secret_params`, `untrusted_params`, `secret_values`, and
/// `untrusted_values` across both entry parameter values and `LoadParam` outputs
/// inside `fdef.body` (`Secret` dominates `Untrusted`).
pub(crate) fn collect_target_param_taints(
    pre_spec: &ZirModule,
    fid: FuncId,
    seeds: &BtaSeeds,
) -> Result<Vec<InputTaint>, RtCompileError> {
    let Some(fdef) = pre_spec.funcs.get(fid) else {
        return Err(RtCompileError::Mix(MixError::TargetFuncOutOfBounds {
            func: fid,
            count: pre_spec.funcs.len(),
        }));
    };
    let Some(reg) = pre_spec.regions.get(fdef.body) else {
        return Ok(Vec::new());
    };
    let mut taints = Vec::with_capacity(reg.params.len());
    for (idx, &pvid) in reg.params.iter().enumerate() {
        let slot = u32::try_from(idx).unwrap_or(u32::MAX);
        let t = if seeds.secret_params.contains(&(fid, slot)) || seeds.secret_values.contains(&pvid)
        {
            InputTaint::Secret
        } else if seeds.untrusted_params.contains(&(fid, slot))
            || seeds.untrusted_values.contains(&pvid)
        {
            InputTaint::Untrusted
        } else {
            InputTaint::Clean
        };
        taints.push(t);
    }
    for &nid in &reg.nodes {
        if let Some(node) = pre_spec.nodes.get(nid)
            && let NodeKind::LoadParam { index } = node.kind
            && let Some(slot_taint) = taints.get_mut(index as usize)
        {
            for &out_vid in pre_spec.node_outputs(nid).unwrap_or(&[]) {
                if seeds.secret_values.contains(&out_vid) {
                    *slot_taint = InputTaint::Secret;
                } else if seeds.untrusted_values.contains(&out_vid)
                    && *slot_taint == InputTaint::Clean
                {
                    *slot_taint = InputTaint::Untrusted;
                }
            }
        }
    }
    Ok(taints)
}

/// Validates capability, limits, target, source taint, static input taints,
/// `BtaSeeds` security annotations, and target arity fail-closed.
pub fn validate_admission(
    capability: Option<&CompileCapabilityGrant>,
    source_taint: InputTaint,
    target: Option<(FuncId, &[InputTaint])>,
    static_inputs: &[StaticInput],
    seeds: &BtaSeeds,
    config: &RtCompileConfig,
    needs_self_app: bool,
) -> Result<Vec<SpecArg>, RtCompileError> {
    let cap = capability.ok_or(RtCompileRefusal::MissingCompilerCapability)?;
    config.validate()?;
    cap.validate_for(config.limits, needs_self_app)?;
    check_taint(source_taint, None)?;
    for (idx, si) in static_inputs.iter().enumerate() {
        check_taint(si.taint, Some(idx))?;
    }
    let Some((fid, param_taints)) = target else {
        if !static_inputs.is_empty() {
            return Err(RtCompileRefusal::StaticArgArityMismatch {
                expected: 0,
                got: static_inputs.len(),
            }
            .into());
        }
        return Ok(Vec::new());
    };
    if static_inputs.len() > param_taints.len() {
        return Err(RtCompileRefusal::StaticArgArityMismatch {
            expected: param_taints.len(),
            got: static_inputs.len(),
        }
        .into());
    }
    if seeds.cryptosafe_funcs.contains(&fid) && static_inputs.iter().any(|s| !s.arg.is_dynamic()) {
        return Err(RtCompileRefusal::SecretInputForbidden { index: None }.into());
    }
    let mut clean_args = Vec::with_capacity(static_inputs.len());
    for (idx, si) in static_inputs.iter().enumerate() {
        if !si.arg.is_dynamic()
            && let Some(&ptaint) = param_taints.get(idx)
        {
            check_taint(ptaint, Some(idx))?;
        }
        clean_args.push(si.arg.clone());
    }
    Ok(clean_args)
}

pub(crate) fn check_taint(taint: InputTaint, index: Option<usize>) -> Result<(), RtCompileError> {
    match taint {
        InputTaint::Clean => Ok(()),
        InputTaint::Untrusted => Err(RtCompileRefusal::TaintedStaticInput { index }.into()),
        InputTaint::Secret => Err(RtCompileRefusal::SecretInputForbidden { index }.into()),
    }
}

/// Computes a canonical, interning-order-independent BLAKE3 digest over every
/// semantic field of [`BtaSeeds`] (`@cryptosafe`, `#secret`, `#untrusted`,
/// `@hash` pinned ports, stage lifts, spec masks, and shape/hint triggers) so
/// distinct security or staging seeds never collide in [`crate::rt_compile::RtCompileCache`].
#[must_use]
pub fn hash_bta_seeds(seeds: &BtaSeeds, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_RT_COMPILE_SEEDS);
    hash_seed_stage_and_taint(&mut h, seeds, interner);
    hash_seed_sets(&mut h, seeds);
    hash_seed_maps_and_triggers(&mut h, seeds, interner);
    h.finish()
}

fn hash_seed_stage_and_taint(h: &mut Hasher, seeds: &BtaSeeds, interner: &Interner) {
    write_sorted(
        h,
        seeds
            .pinned_ports
            .iter()
            .map(|s| interner.resolve(*s).unwrap_or("")),
        |h, name| {
            h.write_u64(name.len() as u64);
            h.write_bytes(name.as_bytes());
        },
    );
    write_sorted(
        h,
        seeds
            .static_params
            .iter()
            .map(|(&(f, p), &lvl)| (f.0, p, lvl.0)),
        |h, (f, p, lvl)| {
            h.write_u32(f);
            h.write_u32(p);
            h.write_u32(u32::from(lvl));
        },
    );
    write_sorted(
        h,
        seeds.settled_values.iter().map(|(&v, &lvl)| (v.0, lvl.0)),
        |h, (v, lvl)| {
            h.write_u32(v);
            h.write_u32(u32::from(lvl));
        },
    );
    write_sorted(
        h,
        seeds.untrusted_params.iter().map(|&(f, p)| (f.0, p)),
        |h, (f, p)| {
            h.write_u32(f);
            h.write_u32(p);
        },
    );
    write_sorted(
        h,
        seeds.secret_params.iter().map(|&(f, p)| (f.0, p)),
        |h, (f, p)| {
            h.write_u32(f);
            h.write_u32(p);
        },
    );
}

fn hash_seed_sets(h: &mut Hasher, seeds: &BtaSeeds) {
    write_sorted(
        h,
        seeds.untrusted_values.iter().map(|v| v.0),
        Hasher::write_u32,
    );
    write_sorted(
        h,
        seeds.secret_values.iter().map(|v| v.0),
        Hasher::write_u32,
    );
    write_sorted(
        h,
        seeds.cryptosafe_funcs.iter().map(|f| f.0),
        Hasher::write_u32,
    );
    write_sorted(h, seeds.impure_funcs.iter().map(|f| f.0), Hasher::write_u32);
    write_sorted(h, seeds.hint_values.iter().map(|v| v.0), Hasher::write_u32);
    write_sorted(h, seeds.hint_nodes.iter().map(|n| n.0), Hasher::write_u32);
    write_sorted(h, seeds.proof_values.iter().map(|v| v.0), Hasher::write_u32);
    write_sorted(h, seeds.proof_nodes.iter().map(|n| n.0), Hasher::write_u32);
    write_sorted(
        h,
        seeds.stage_lifts.iter().map(|(&n, &lvl)| (n.0, lvl.0)),
        |h, (n, lvl)| {
            h.write_u32(n);
            h.write_u32(u32::from(lvl));
        },
    );
}

fn hash_seed_maps_and_triggers(h: &mut Hasher, seeds: &BtaSeeds, interner: &Interner) {
    write_sorted(
        h,
        seeds
            .spec_masks
            .iter()
            .map(|(&f, m)| (f.0, m.arity, m.params.as_slice())),
        |h, (f, arity, params)| {
            h.write_u32(f);
            h.write_u64(arity as u64);
            h.write_u64(params.len() as u64);
            for &p in params {
                h.write_u64(p as u64);
            }
        },
    );
    write_sorted(
        h,
        seeds.func_defs.iter().map(|(&f, &d)| (f.0, d.0)),
        |h, (f, d)| {
            h.write_u32(f);
            h.write_u32(d);
        },
    );
    write_sorted(
        h,
        seeds.shape_triggers.triggers.iter().map(|t| {
            let sym_name = t.target_sym.and_then(|s| interner.resolve(s)).unwrap_or("");
            (t.func_def.0, t.kind.tag(), t.param_slot, sym_name)
        }),
        |h, (def, kind, slot, sym_name)| {
            h.write_u32(def);
            h.write_u8(kind);
            h.write_u64(slot.map_or(u64::MAX, |s| s as u64));
            h.write_u64(sym_name.len() as u64);
            h.write_bytes(sym_name.as_bytes());
        },
    );
    write_sorted(
        h,
        seeds
            .shape_triggers
            .hint_reads
            .iter()
            .map(|r| (r.func_def.0, r.kind as u8)),
        |h, (def, kind)| {
            h.write_u32(def);
            h.write_u8(kind);
        },
    );
}

fn write_sorted<T: Ord>(
    h: &mut Hasher,
    items: impl IntoIterator<Item = T>,
    mut write: impl FnMut(&mut Hasher, T),
) {
    let mut v: Vec<T> = items.into_iter().collect();
    v.sort_unstable();
    h.write_u64(v.len() as u64);
    for item in v {
        write(h, item);
    }
}
