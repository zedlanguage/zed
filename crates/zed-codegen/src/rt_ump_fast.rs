//! Cranelift symbol declarations, JIT registrations, and re-exported C-ABI shims
//! for unconditional statically-unique (`rc == 1`) Perceus operations (`UMP-1B-SHIMS`).

use cranelift_codegen::ir::types::{self, I8, I32, I64};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi::{zed_rt_assert_unique, zed_rt_drop_unique};

use crate::CodegenError;
use crate::abi_map::make_sig;

pub use crate::rt_ump_fast_shims::{
    zed_jit_atom_wrap_reuse_unique_owned, zed_jit_drop_residual_unique_owned,
    zed_jit_record_make_reuse_unique_owned, zed_jit_record_take_unique_owned,
    zed_jit_tuple_reuse_unique_owned, zed_jit_tuple_take_unique_owned,
};

/// Cranelift module symbol handles for `UMP-1B` statically-unique (`rc == 1`) Perceus shims.
#[derive(Clone, Copy, Debug)]
pub struct UmpRtSymbols {
    /// `zed_rt_drop_unique(ctx, w)` (`UMP-1B-RT`)
    pub drop_unique: ClifFuncId,
    /// `zed_rt_assert_unique(ctx, w) -> u8` (`UMP-1B-RT` poisoned-heap oracle)
    pub assert_unique: ClifFuncId,
    /// `zed_jit_tuple_reuse_unique_owned(ctx, atoms, old, ptr, len) -> Word`
    pub tuple_reuse_unique: ClifFuncId,
    /// `zed_jit_record_make_reuse_unique_owned(ctx, atoms, old, ptr, len) -> Word`
    pub record_make_reuse_unique: ClifFuncId,
    /// `zed_jit_atom_wrap_reuse_unique_owned(ctx, atoms, old, tag, ptr, len) -> Word`
    pub atom_wrap_reuse_unique: ClifFuncId,
    /// `zed_jit_tuple_take_unique_owned(ctx, atoms, tup, idx) -> Word`
    pub tuple_take_unique: ClifFuncId,
    /// `zed_jit_record_take_unique_owned(ctx, atoms, rec, field_id) -> Word`
    pub record_take_unique: ClifFuncId,
    /// `zed_jit_drop_residual_unique_owned(ctx, agg, remaining_mask)`
    pub drop_residual_unique: ClifFuncId,
}

const WORD_RET: &[types::Type] = &[I64, I64];

const UMP_SYMBOL_SPECS: [(&str, &[types::Type], &[types::Type]); 8] = [
    ("zed_rt_drop_unique", &[I64, I64, I64], &[]),
    ("zed_rt_assert_unique", &[I64, I64, I64], &[I8]),
    ("zed_jit_tuple_reuse_unique_owned", &[I64; 6], WORD_RET),
    (
        "zed_jit_record_make_reuse_unique_owned",
        &[I64; 6],
        WORD_RET,
    ),
    (
        "zed_jit_atom_wrap_reuse_unique_owned",
        &[I64, I64, I64, I64, I32, I64, I64],
        WORD_RET,
    ),
    ("zed_jit_tuple_take_unique_owned", &[I64; 5], WORD_RET),
    (
        "zed_jit_record_take_unique_owned",
        &[I64, I64, I64, I64, I32],
        WORD_RET,
    ),
    ("zed_jit_drop_residual_unique_owned", &[I64; 4], &[]),
];

/// Registers `UMP-1B` statically-unique Perceus C-ABI shims with a Cranelift [`JITBuilder`].
pub fn register_ump_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol("zed_rt_drop_unique", zed_rt_drop_unique as *const u8);
    builder.symbol("zed_rt_assert_unique", zed_rt_assert_unique as *const u8);
    builder.symbol(
        "zed_jit_tuple_reuse_unique_owned",
        zed_jit_tuple_reuse_unique_owned as *const u8,
    );
    builder.symbol(
        "zed_jit_record_make_reuse_unique_owned",
        zed_jit_record_make_reuse_unique_owned as *const u8,
    );
    builder.symbol(
        "zed_jit_atom_wrap_reuse_unique_owned",
        zed_jit_atom_wrap_reuse_unique_owned as *const u8,
    );
    builder.symbol(
        "zed_jit_tuple_take_unique_owned",
        zed_jit_tuple_take_unique_owned as *const u8,
    );
    builder.symbol(
        "zed_jit_record_take_unique_owned",
        zed_jit_record_take_unique_owned as *const u8,
    );
    builder.symbol(
        "zed_jit_drop_residual_unique_owned",
        zed_jit_drop_residual_unique_owned as *const u8,
    );
}

/// Declares all `UMP-1B` statically-unique Perceus C-ABI shims in `module`.
///
/// # Errors
/// Returns [`CodegenError`] if Cranelift rejects any function import declaration.
pub fn declare_ump_rt_symbols<M: Module>(module: &mut M) -> Result<UmpRtSymbols, CodegenError> {
    let mut ids = [ClifFuncId::from_u32(0); 8];
    for (slot, &(name, params, rets)) in ids.iter_mut().zip(&UMP_SYMBOL_SPECS) {
        let sig = make_sig(module, params, rets);
        *slot = module.declare_function(name, Linkage::Import, &sig)?;
    }
    Ok(UmpRtSymbols {
        drop_unique: ids[0],
        assert_unique: ids[1],
        tuple_reuse_unique: ids[2],
        record_make_reuse_unique: ids[3],
        atom_wrap_reuse_unique: ids[4],
        tuple_take_unique: ids[5],
        record_take_unique: ids[6],
        drop_residual_unique: ids[7],
    })
}
