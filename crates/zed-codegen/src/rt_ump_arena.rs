//! Cranelift symbol declarations and JIT registrations for scoped bump
//! `RegionArena` runtime entrypoints (`UMP-3B-WIRE`).

use cranelift_codegen::ir::types::{self, I64};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi::{
    zed_rt_arena_alloc_flat_i64, zed_rt_arena_alloc_tuple, zed_rt_arena_enter, zed_rt_arena_leave,
};

use crate::CodegenError;
use crate::abi_map::make_sig;

/// Cranelift module symbol handles for `UMP-3B` scoped bump `RegionArena` C-ABI entrypoints.
#[derive(Clone, Copy, Debug)]
pub struct UmpArenaRtSymbols {
    /// `zed_rt_arena_enter(ctx) -> u64`
    pub enter: ClifFuncId,
    /// `zed_rt_arena_leave(ctx, mark)`
    pub leave: ClifFuncId,
    /// `zed_rt_arena_alloc_flat_i64(ctx, len) -> Word`
    pub alloc_flat_i64: ClifFuncId,
    /// `zed_rt_arena_alloc_tuple(ctx, ptr, len) -> Word`
    pub alloc_tuple: ClifFuncId,
}

const WORD_RET: &[types::Type] = &[I64, I64];

const ARENA_SYMBOL_SPECS: [(&str, &[types::Type], &[types::Type]); 4] = [
    ("zed_rt_arena_enter", &[I64], &[I64]),
    ("zed_rt_arena_leave", &[I64, I64], &[]),
    ("zed_rt_arena_alloc_flat_i64", &[I64, I64], WORD_RET),
    ("zed_rt_arena_alloc_tuple", &[I64, I64, I64], WORD_RET),
];

/// Registers `UMP-3B` `RegionArena` C-ABI entrypoints with a Cranelift [`JITBuilder`].
pub fn register_ump_arena_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol("zed_rt_arena_enter", zed_rt_arena_enter as *const u8);
    builder.symbol("zed_rt_arena_leave", zed_rt_arena_leave as *const u8);
    builder.symbol(
        "zed_rt_arena_alloc_flat_i64",
        zed_rt_arena_alloc_flat_i64 as *const u8,
    );
    builder.symbol(
        "zed_rt_arena_alloc_tuple",
        zed_rt_arena_alloc_tuple as *const u8,
    );
}

/// Declares all `UMP-3B` `RegionArena` C-ABI entrypoints in `module`.
///
/// # Errors
/// Returns [`CodegenError`] if Cranelift rejects any function import declaration.
pub fn declare_ump_arena_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<UmpArenaRtSymbols, CodegenError> {
    let mut ids = [ClifFuncId::from_u32(0); 4];
    for (slot, &(name, params, rets)) in ids.iter_mut().zip(&ARENA_SYMBOL_SPECS) {
        let sig = make_sig(module, params, rets);
        *slot = module.declare_function(name, Linkage::Import, &sig)?;
    }
    Ok(UmpArenaRtSymbols {
        enter: ids[0],
        leave: ids[1],
        alloc_flat_i64: ids[2],
        alloc_tuple: ids[3],
    })
}
