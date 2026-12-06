//! Framed BLAKE3 plan digests and zero-allocation lookup cache for
//! [`super::ForeignCallLoweringPlan`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, Hasher};

use super::error::FfiCallError;
use super::plan_types::{
    ForeignCallLoweringPlan, ForeignExecutionModel, ForeignImportDecl, ForeignParamMarshaling,
    ForeignReturnMarshaling,
};

/// Framed BLAKE3 domain tag for [`compute_foreign_call_digest`].
pub const FOREIGN_CALL_HASH_DOMAIN: &str = "zed.codegen.ffi_call.plan.v1";

/// Computes the deterministic framed BLAKE3 digest for a lowered `@foreign` call plan.
#[must_use]
pub fn compute_foreign_call_digest(
    decl: &ForeignImportDecl,
    plan: &ForeignCallLoweringPlan,
) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str(FOREIGN_CALL_HASH_DOMAIN);
    h.write_str(&plan.library);
    h.write_str(&plan.symbol);
    h.write_bytes(plan.abi_digest.as_bytes());
    h.write_u8(decl.execution.tag());
    if let ForeignExecutionModel::DedicatedThread { thread_tag } = &decl.execution {
        h.write_str(thread_tag);
    }
    h.write_bool(plan.commutes_all);
    h.write_bool(plan.includes_lost_atom);
    match plan.fp_isolation_reg {
        Some(reg) => {
            h.write_u8(1);
            h.write_u8(reg.tag());
        }
        None => h.write_u8(0),
    }
    hash_param_marshaling(&mut h, &decl.param_marshaling);
    hash_return_marshaling(&mut h, &decl.return_marshaling);
    h.finish()
}

fn hash_param_marshaling(h: &mut Hasher, params: &[ForeignParamMarshaling]) {
    h.write_u64(params.len() as u64);
    for pm in params {
        h.write_u8(pm.tag());
        match pm {
            ForeignParamMarshaling::BorrowedPtr {
                required_align,
                nullable,
            } => {
                h.write_u32(*required_align);
                h.write_bool(*nullable);
            }
            ForeignParamMarshaling::ConsumesHandle {
                unless_return_code,
                is_must_consume,
            } => {
                h.write_bool(unless_return_code.is_some());
                if let Some(code) = unless_return_code {
                    h.write_u64(*code as u64);
                }
                h.write_bool(*is_must_consume);
            }
            ForeignParamMarshaling::HeldByParam {
                holder_param_idx,
                aligned,
            } => {
                h.write_u64(*holder_param_idx as u64);
                h.write_u32(*aligned);
            }
            ForeignParamMarshaling::TransferArena { arena_name } => h.write_str(arena_name),
            ForeignParamMarshaling::ByValue
            | ForeignParamMarshaling::DropsHeld
            | ForeignParamMarshaling::NotPassedDuringStop => {}
        }
    }
}

fn hash_return_marshaling(h: &mut Hasher, rm: &ForeignReturnMarshaling) {
    h.write_u8(rm.tag());
    match rm {
        ForeignReturnMarshaling::PlainValue => {}
        ForeignReturnMarshaling::OwnedHandle {
            release_fn,
            must_consume_by,
            on_abort,
            keeps_param_indices,
            required_align,
        } => {
            h.write_bool(release_fn.is_some());
            if let Some(rf) = release_fn {
                h.write_str(rf);
            }
            h.write_u64(must_consume_by.len() as u64);
            for c in must_consume_by {
                h.write_str(c);
            }
            h.write_bool(on_abort.is_some());
            if let Some(ab) = on_abort {
                h.write_str(ab);
            }
            let mut canonical_keeps = keeps_param_indices.clone();
            canonical_keeps.sort_unstable();
            canonical_keeps.dedup();
            h.write_u64(canonical_keeps.len() as u64);
            for &ki in &canonical_keeps {
                h.write_u64(ki as u64);
            }
            h.write_u32(*required_align);
        }
        ForeignReturnMarshaling::FallibleStatus {
            ok_codes,
            failure_atom,
        } => {
            h.write_u64(ok_codes.len() as u64);
            for &c in ok_codes {
                h.write_u64(c as u64);
            }
            h.write_str(failure_atom);
        }
        ForeignReturnMarshaling::HandedBackFromArg { arg_index } => {
            h.write_u64(*arg_index as u64);
        }
    }
}

/// Dense cache of lowered [`ForeignCallLoweringPlan`] entries with `O(1)`
/// zero-allocation indexed access and `O(log N)` zero-allocation lookup by `(library, symbol)`.
#[derive(Clone, Debug, Default)]
pub struct ForeignCallPlanCache {
    plans: Vec<ForeignCallLoweringPlan>,
    by_lib: BTreeMap<String, BTreeMap<String, usize>>,
}

impl ForeignCallPlanCache {
    /// Creates an empty plan cache.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts a lowered plan in `O(log N)` time and returns its dense index,
    /// rejecting duplicate `(library, symbol)` entries.
    pub fn insert(&mut self, plan: ForeignCallLoweringPlan) -> Result<usize, FfiCallError> {
        let by_sym = self.by_lib.entry(plan.library.clone()).or_default();
        if by_sym.contains_key(&plan.symbol) {
            return Err(FfiCallError::DuplicateForeignCallPlan {
                library: plan.library,
                symbol: plan.symbol,
            });
        }
        let idx = self.plans.len();
        by_sym.insert(plan.symbol.clone(), idx);
        self.plans.push(plan);
        Ok(idx)
    }

    /// Returns the number of cached plans (`O(1)`).
    #[must_use]
    pub fn len(&self) -> usize {
        self.plans.len()
    }

    /// Returns `true` iff no plans are cached.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.plans.is_empty()
    }

    /// Zero-allocation `O(1)` plan lookup by dense index.
    #[must_use]
    pub fn get_by_index(&self, idx: usize) -> Option<&ForeignCallLoweringPlan> {
        self.plans.get(idx)
    }

    /// Zero-allocation `O(log N)` lookup by `(library, symbol)`.
    #[must_use]
    pub fn lookup(&self, library: &str, symbol: &str) -> Option<&ForeignCallLoweringPlan> {
        let &idx = self.by_lib.get(library)?.get(symbol)?;
        self.plans.get(idx)
    }
}
