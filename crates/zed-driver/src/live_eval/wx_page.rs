//! Sealed immutable W^X [`WxCodePage`] backed by Cranelift `JitModule` and
//! copyable [`LiveFnHandle`] descriptor with guaranteed `live_objects() == 0`
//! Perceus teardown (`design/05-08 §2.1`).

#![forbid(unsafe_code)]

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_hash::Digest;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_zir::{FuncId, ZirType};

use crate::check_zero_leaks;
use crate::live_eval::cap::{ExecutionTier, FnSlotId, WxPageId};
use crate::live_eval::types::{LiveEvalError, VerifiedZirArtifact, codegen_err, runtime_err};
use crate::value_codec::{kernel_to_word, word_to_kernel};

/// Sealed immutable W^X native executable code page backed by an owned finalized
/// Cranelift [`JitModule`]. Never mutated in place; unmapped deterministically on `Drop`.
pub struct WxCodePage {
    page_id: WxPageId,
    jit: JitModule,
    entry_func: FuncId,
    param_count: usize,
    param_types: Vec<ZirType>,
    sig_hash: Digest,
    alpha_hash: Digest,
    epoch: u64,
    stack_limit: u32,
}

impl WxCodePage {
    /// Lowers a verified [`VerifiedZirArtifact`] into a freshly sealed W^X
    /// native executable code page (`RW -> RX`).
    pub(crate) fn compile_from_artifact(
        page_id: WxPageId,
        artifact: &VerifiedZirArtifact,
        opt_level: OptLevel,
        enable_proof_opts: bool,
        stack_limit: u32,
        epoch: u64,
    ) -> Result<Self, LiveEvalError> {
        let jit = JitModule::compile(
            &artifact.module,
            &artifact.rc_plan,
            JitConfig {
                opt_level,
                enable_proof_opts,
                atoms: artifact.atoms,
            },
        )
        .map_err(codegen_err)?;
        let param_types = extract_param_types(artifact, artifact.entry_func);
        Ok(Self {
            page_id,
            jit,
            entry_func: artifact.entry_func,
            param_count: artifact.param_count,
            param_types,
            sig_hash: artifact.sig_hash,
            alpha_hash: artifact.alpha_hash,
            epoch,
            stack_limit,
        })
    }

    /// Returns this code page's unique monotonic [`WxPageId`].
    #[inline]
    #[must_use]
    pub const fn page_id(&self) -> WxPageId {
        self.page_id
    }

    /// Returns the entry function's canonical signature digest.
    #[inline]
    #[must_use]
    pub const fn sig_hash(&self) -> Digest {
        self.sig_hash
    }

    /// Returns the module's canonical α-invariant ZIR digest.
    #[inline]
    #[must_use]
    pub const fn alpha_hash(&self) -> Digest {
        self.alpha_hash
    }

    /// Returns the epoch at which this W^X code page was published.
    #[inline]
    #[must_use]
    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Invokes this sealed W^X page with [`Value`] arguments while guaranteeing
    /// exact Perceus teardown (`live_objects() == 0`) on both success and error.
    pub fn invoke_values(&self, args: &[Value]) -> Result<Value, LiveEvalError> {
        self.invoke_values_entry(self.entry_func, self.param_count, &self.param_types, args)
    }

    pub(crate) fn invoke_values_entry(
        &self,
        entry_func: FuncId,
        param_count: usize,
        param_types: &[ZirType],
        args: &[Value],
    ) -> Result<Value, LiveEvalError> {
        if args.len() != param_count {
            return Err(LiveEvalError::ArityMismatch {
                expected: param_count,
                got: args.len(),
            });
        }
        for (idx, (arg, expected)) in args.iter().zip(param_types.iter()).enumerate() {
            if !value_matches_zir_type(arg, expected) {
                return Err(LiveEvalError::RuntimeError {
                    reason: format!(
                        "argument {idx} type mismatch: expected {expected:?}, got {arg:?}"
                    ),
                });
            }
        }
        let mut rt = RtContext::new(self.stack_limit);
        let mut owned_args = Vec::with_capacity(args.len());
        let mut conv_err = None;
        for arg in args {
            match kernel_to_word(&mut rt, arg) {
                Ok(w) => owned_args.push(w),
                Err(e) => {
                    conv_err = Some(LiveEvalError::RuntimeError {
                        reason: e.to_string(),
                    });
                    break;
                }
            }
        }
        let decoded = if let Some(err) = conv_err {
            Err(err)
        } else {
            let refs: Vec<&OwnedWord> = owned_args.iter().collect();
            match self.jit.call_func_owned(entry_func, &mut rt, &refs) {
                Ok(word) => {
                    let out = decode_owned_word(&rt, &word);
                    owned_args.push(word);
                    out
                }
                Err(e) => Err(LiveEvalError::CodegenFailed {
                    reason: e.to_string(),
                }),
            }
        };
        release_and_verify_zero_leaks(&mut rt, owned_args)?;
        decoded
    }

    /// Zero-allocation `O(1)` scalar `int -> int` fast path on a pre-allocated
    /// [`RtContext`] for pinned hardware-PMU `ExpectZero` verification.
    pub fn invoke_i64_zero_alloc(
        &self,
        rt: &mut RtContext,
        arg: &OwnedWord,
    ) -> Result<i64, LiveEvalError> {
        self.invoke_i64_zero_alloc_entry(self.entry_func, self.param_count, rt, arg)
    }

    pub(crate) fn invoke_i64_zero_alloc_entry(
        &self,
        entry_func: FuncId,
        param_count: usize,
        rt: &mut RtContext,
        arg: &OwnedWord,
    ) -> Result<i64, LiveEvalError> {
        if param_count != 1 {
            return Err(LiveEvalError::ArityMismatch {
                expected: param_count,
                got: 1,
            });
        }
        let live_before = rt.heap.live_objects();
        let out = self
            .jit
            .call_func_owned(entry_func, rt, &[arg])
            .map_err(codegen_err)?;
        let val = out.as_int();
        rt.heap.release(out).map_err(runtime_err)?;
        let live_after = rt.heap.live_objects();
        if live_after != live_before {
            return Err(LiveEvalError::HeapLeak {
                live_objects: live_after,
            });
        }
        let Some(num) = val else {
            return Err(runtime_err("native fast path returned non-i64 value"));
        };
        Ok(num)
    }

    /// Invokes this sealed W^X page directly on live Perceus [`OwnedWord`] arguments
    /// inside caller-owned `rt`, returning the resulting [`OwnedWord`] without
    /// intermediate value-codec serialization.
    pub fn invoke_owned_words(
        &self,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, LiveEvalError> {
        self.invoke_owned_words_entry(self.entry_func, self.param_count, rt, args)
    }

    pub(crate) fn invoke_owned_words_entry(
        &self,
        entry_func: FuncId,
        param_count: usize,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, LiveEvalError> {
        if args.len() != param_count {
            return Err(LiveEvalError::ArityMismatch {
                expected: param_count,
                got: args.len(),
            });
        }
        self.jit
            .call_func_owned(entry_func, rt, args)
            .map_err(codegen_err)
    }
}

pub(crate) fn value_matches_zir_type(root_val: &Value, root_ty: &ZirType) -> bool {
    let mut choices: Vec<Vec<(&Value, &ZirType)>> = vec![vec![(root_val, root_ty)]];
    'branch: while let Some(mut work) = choices.pop() {
        while let Some((val, ty)) = work.pop() {
            match (val, ty) {
                (_, ZirType::Unknown | ZirType::State(_)) => {}
                (_, ZirType::Union(alts)) => {
                    for alt in alts {
                        let mut next = work.clone();
                        next.push((val, alt));
                        choices.push(next);
                    }
                    continue 'branch;
                }
                (Value::Unit, ZirType::Unit)
                | (Value::Bool(_), ZirType::Bool)
                | (Value::Int(_), ZirType::Int)
                | (Value::Rat(_), ZirType::Rat)
                | (Value::F64(_), ZirType::F64 | ZirType::F32)
                | (Value::Str(_), ZirType::Str)
                | (Value::Bytes(_), ZirType::Bytes)
                | (Value::Range(_), ZirType::Range(_))
                | (Value::IntervalSet(_), ZirType::Record(_))
                | (Value::Family(_), ZirType::Map(_, _) | ZirType::Set(_))
                | (Value::Closure(_), ZirType::Function { .. }) => {}
                (Value::Tuple(xs), ZirType::Array(elem)) => {
                    for x in xs {
                        work.push((x, elem));
                    }
                }
                (Value::Tuple(xs), ZirType::Tuple(ts)) => {
                    if xs.len() != ts.len() {
                        continue 'branch;
                    }
                    for (x, t) in xs.iter().zip(ts.iter()) {
                        work.push((x, t));
                    }
                }
                (Value::Record(fs), ZirType::Record(ets)) => {
                    if fs.len() != ets.len() {
                        continue 'branch;
                    }
                    for (fid, et) in ets {
                        let Some(fv) = fs.get(fid) else {
                            continue 'branch;
                        };
                        work.push((fv, et));
                    }
                }
                (Value::Atom { name, .. }, ZirType::Atom(exp)) => {
                    if !exp.is_none_or(|e| e == *name) {
                        continue 'branch;
                    }
                }
                _ => continue 'branch,
            }
        }
        return true;
    }
    false
}

fn decode_owned_word(rt: &RtContext, word: &OwnedWord) -> Result<Value, LiveEvalError> {
    let wref = word.as_ref(&rt.heap).map_err(runtime_err)?;
    word_to_kernel(rt, wref).map_err(runtime_err)
}

pub(crate) fn release_and_verify_zero_leaks(
    rt: &mut RtContext,
    words: Vec<OwnedWord>,
) -> Result<(), LiveEvalError> {
    for w in words {
        rt.heap.release(w).map_err(runtime_err)?;
    }
    if check_zero_leaks(rt).is_err() {
        return Err(LiveEvalError::HeapLeak {
            live_objects: rt.heap.live_objects(),
        });
    }
    Ok(())
}

/// Lightweight handle identifying a verified native function spliced into a
/// [`crate::live_eval::LiveCodeTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LiveFnHandle {
    pub(crate) slot: FnSlotId,
    pub(crate) version: u64,
    pub(crate) page_id: WxPageId,
    pub(crate) sig_hash: Digest,
    pub(crate) alpha_hash: Digest,
    pub(crate) tier: ExecutionTier,
    pub(crate) epoch: u64,
}

impl LiveFnHandle {
    /// Returns the logical [`FnSlotId`] assigned in [`crate::live_eval::LiveCodeTable`].
    #[inline]
    #[must_use]
    pub const fn slot(&self) -> FnSlotId {
        self.slot
    }

    /// Returns the slot version when this handle was created.
    #[inline]
    #[must_use]
    pub const fn version(&self) -> u64 {
        self.version
    }

    /// Returns the unique [`WxPageId`] of the compiled W^X code page.
    #[inline]
    #[must_use]
    pub const fn page_id(&self) -> WxPageId {
        self.page_id
    }

    /// Returns the canonical entry signature digest.
    #[inline]
    #[must_use]
    pub const fn sig_hash(&self) -> Digest {
        self.sig_hash
    }

    /// Returns the canonical α-invariant ZIR digest.
    #[inline]
    #[must_use]
    pub const fn alpha_hash(&self) -> Digest {
        self.alpha_hash
    }

    /// Returns the execution tier (`ExecutionTier::NativeCodePage`).
    #[inline]
    #[must_use]
    pub const fn tier(&self) -> ExecutionTier {
        self.tier
    }

    /// Returns the publication epoch of this handle.
    #[inline]
    #[must_use]
    pub const fn epoch(&self) -> u64 {
        self.epoch
    }
}

pub(crate) fn extract_param_types(
    artifact: &VerifiedZirArtifact,
    entry_func: FuncId,
) -> Vec<ZirType> {
    artifact
        .module
        .funcs
        .get(entry_func)
        .and_then(|f| artifact.module.regions.get(f.body))
        .map(|r| {
            r.params
                .iter()
                .map(|&v| {
                    artifact
                        .module
                        .edge_fact(v)
                        .map_or(ZirType::Unknown, |e| e.ty.clone())
                })
                .collect()
        })
        .unwrap_or_default()
}
