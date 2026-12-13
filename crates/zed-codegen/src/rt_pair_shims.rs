//! Cranelift symbol declarations and JIT registrations for compact 24-byte
//! [`zed_rt::NichedPairNode`] trees and 56-byte slab-backed 2-tuples (`Wave O3-A` / `P0-5`).

use cranelift_codegen::ir::types;
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};

use crate::CodegenError;
use crate::abi_map::make_sig;
use crate::rt_pair::{
    zed_jit_niched_pair_alloc, zed_jit_niched_pair_drop, zed_jit_niched_pair_reuse,
    zed_jit_niched_pair_to_word, zed_jit_tuple_pair_new_owned, zed_jit_word_to_niched_pair,
};

/// Cranelift module symbol handles for compact pair-node & 2-tuple slab shims.
#[derive(Clone, Copy, Debug)]
pub struct PairRtSymbols {
    /// `zed_jit_tuple_pair_new_owned(ctx, atoms, t0, p0, t1, p1) -> Word`
    pub tuple_pair_new: ClifFuncId,
    /// `zed_jit_niched_pair_alloc(ctx, left, right) -> u64`
    pub niched_pair_alloc: ClifFuncId,
    /// `zed_jit_niched_pair_reuse(ctx, old, left, right) -> u64`
    pub niched_pair_reuse: ClifFuncId,
    /// `zed_jit_niched_pair_drop(ctx, raw)`
    pub niched_pair_drop: ClifFuncId,
    /// `zed_jit_niched_pair_to_word(ctx, atoms, raw, sentinel_atom_id) -> Word`
    pub niched_pair_to_word: ClifFuncId,
    /// `zed_jit_word_to_niched_pair(ctx, atoms, tag, payload, sentinel_atom_id) -> u64`
    pub word_to_niched_pair: ClifFuncId,
}

/// Registers compact pair-node and 2-tuple slab C-ABI shims with a Cranelift [`JITBuilder`].
pub(crate) fn register_pair_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_jit_tuple_pair_new_owned",
        zed_jit_tuple_pair_new_owned as *const u8,
    );
    builder.symbol(
        "zed_jit_niched_pair_alloc",
        zed_jit_niched_pair_alloc as *const u8,
    );
    builder.symbol(
        "zed_jit_niched_pair_reuse",
        zed_jit_niched_pair_reuse as *const u8,
    );
    builder.symbol(
        "zed_jit_niched_pair_drop",
        zed_jit_niched_pair_drop as *const u8,
    );
    builder.symbol(
        "zed_jit_niched_pair_to_word",
        zed_jit_niched_pair_to_word as *const u8,
    );
    builder.symbol(
        "zed_jit_word_to_niched_pair",
        zed_jit_word_to_niched_pair as *const u8,
    );
}

fn declare_pair_fn<M: Module>(
    module: &mut M,
    name: &str,
    params: &[types::Type],
    rets: &[types::Type],
) -> Result<ClifFuncId, CodegenError> {
    let sig = make_sig(module, params, rets);
    Ok(module.declare_function(name, Linkage::Import, &sig)?)
}

/// Declares compact pair-node and 2-tuple slab C-ABI shims in `module`.
pub(crate) fn declare_pair_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<PairRtSymbols, CodegenError> {
    use types::{I32, I64};
    let word = &[I64, I64];
    Ok(PairRtSymbols {
        tuple_pair_new: declare_pair_fn(
            module,
            "zed_jit_tuple_pair_new_owned",
            &[I64, I64, I64, I64, I64, I64],
            word,
        )?,
        niched_pair_alloc: declare_pair_fn(
            module,
            "zed_jit_niched_pair_alloc",
            &[I64, I64, I64],
            &[I64],
        )?,
        niched_pair_reuse: declare_pair_fn(
            module,
            "zed_jit_niched_pair_reuse",
            &[I64, I64, I64, I64],
            &[I64],
        )?,
        niched_pair_drop: declare_pair_fn(module, "zed_jit_niched_pair_drop", &[I64, I64], &[])?,
        niched_pair_to_word: declare_pair_fn(
            module,
            "zed_jit_niched_pair_to_word",
            &[I64, I64, I64, I32],
            word,
        )?,
        word_to_niched_pair: declare_pair_fn(
            module,
            "zed_jit_word_to_niched_pair",
            &[I64, I64, I64, I64, I32],
            &[I64],
        )?,
    })
}
