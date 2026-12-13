//! Cranelift runtime C-ABI symbol registration and declarations for `abi_gen`
//! (`FrameRing`, `FrameBank`, `O(|Delta| log n)` `patch`/`splice`, and wavefronts).

use cranelift_codegen::ir::{Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;

use crate::CodegenError;
use crate::abi_map::make_sig;

/// Declared Cranelift `FuncId` handles for `abi_gen` (`FrameRing`, `FrameBank`,
/// `O(|Delta| log n)` `patch`/`splice`, and `Wavefront`) runtime symbols.
#[derive(Clone, Copy, Debug)]
pub struct GenRtSymbols {
    /// `zed_rt_frame_ring_new(tag, cap, slots) -> *mut FrameRing`
    pub frame_ring_new: ClifFuncId,
    /// `zed_rt_frame_ring_push(ctx, ring, ptr, count) -> Word`
    pub frame_ring_push: ClifFuncId,
    /// `zed_rt_frame_ring_push_sentinel(ctx, ring, ptr, count) -> Word`
    pub frame_ring_push_sentinel: ClifFuncId,
    /// `zed_rt_frame_ring_get_rel(ctx, ring, k, slot, oob) -> Word`
    pub frame_ring_get_rel: ClifFuncId,
    /// `zed_rt_frame_ring_get_abs(ctx, ring, gen_idx, slot, oob) -> Word`
    pub frame_ring_get_abs: ClifFuncId,
    /// `zed_rt_frame_ring_len(ring) -> u64`
    pub frame_ring_len: ClifFuncId,
    /// `zed_rt_frame_ring_retained(ring) -> u64`
    pub frame_ring_retained: ClifFuncId,
    /// `zed_rt_frame_ring_snapshot(ctx, ring) -> Word`
    pub frame_ring_snapshot: ClifFuncId,
    /// `zed_rt_frame_ring_free(ctx, ring)`
    pub frame_ring_free: ClifFuncId,
    /// `zed_rt_frame_bank_new(tags, caps, count) -> *mut FrameBank`
    pub frame_bank_new: ClifFuncId,
    /// `zed_rt_frame_bank_push(ctx, bank, vals, count) -> Word`
    pub frame_bank_push: ClifFuncId,
    /// `zed_rt_frame_bank_get_rel(ctx, bank, var, k, oob) -> Word`
    pub frame_bank_get_rel: ClifFuncId,
    /// `zed_rt_frame_bank_get_abs(ctx, bank, var, gen_idx, oob) -> Word`
    pub frame_bank_get_abs: ClifFuncId,
    /// `zed_rt_frame_bank_free(ctx, bank)`
    pub frame_bank_free: ClifFuncId,
    /// `zed_rt_pvec_patch(ctx, arr, delta, flags, atoms) -> Word`
    pub pvec_patch: ClifFuncId,
    /// `zed_rt_pvec_splice(ctx, arr, delta, flags, atoms) -> Word`
    pub pvec_splice: ClifFuncId,
    /// `zed_rt_pmap_patch(ctx, map, delta, flags, atoms) -> Word`
    pub pmap_patch: ClifFuncId,
    /// `zed_rt_wavefront_hyperplane_run(...) -> i64`
    pub wf_hyperplane_run: ClifFuncId,
    /// `zed_rt_wavefront_grid_2d_run(...) -> i64`
    pub wf_grid_2d_run: ClifFuncId,
    /// `zed_rt_wavefront_stencil_1d_run(...) -> i64`
    pub wf_stencil_1d_run: ClifFuncId,
    /// `zed_rt_wavefront_edit_distance(...) -> i64`
    pub wf_edit_distance: ClifFuncId,
    /// `zed_rt_wavefront_tiled_2d_run(...) -> i64`
    pub wf_tiled_2d_run: ClifFuncId,
    /// `zed_rt_wavefront_tiled_edit_distance(...) -> i64`
    pub wf_tiled_edit_distance: ClifFuncId,
    /// `zed_rt_wavefront_tiled_2d_family_run(ctx, args_ptr) -> i64`
    pub wf_tiled_2d_family_run: ClifFuncId,
}

const I64: Type = types::I64;
const I32: Type = types::I32;
const I8: Type = types::I8;
const WORD: &[Type] = &[I64, I64];
const PATCH_ARGS: &[Type] = &[I64, I64, I64, I64, I64, I32, I64];
const WF_HYP_ARGS: &[Type] = &[I64; 12];
const WF_GRID_ARGS: &[Type] = &[I64; 13];
const WF_STENCIL_ARGS: &[Type] = &[I64; 8];
const WF_TILED_2D_ARGS: &[Type] = &[I64; 14];
const WF_TILED_EDIT_ARGS: &[Type] = &[I64; 7];

const GEN_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_rt_frame_ring_new", &[I8, I32, I64], &[I64]),
    ("zed_rt_frame_ring_push", &[I64, I64, I64, I64], WORD),
    (
        "zed_rt_frame_ring_push_sentinel",
        &[I64, I64, I64, I64],
        WORD,
    ),
    (
        "zed_rt_frame_ring_get_rel",
        &[I64, I64, I64, I64, I32],
        WORD,
    ),
    (
        "zed_rt_frame_ring_get_abs",
        &[I64, I64, I64, I64, I32],
        WORD,
    ),
    ("zed_rt_frame_ring_len", &[I64], &[I64]),
    ("zed_rt_frame_ring_retained", &[I64], &[I64]),
    ("zed_rt_frame_ring_snapshot", &[I64, I64], WORD),
    ("zed_rt_frame_ring_free", &[I64, I64], &[]),
    ("zed_rt_frame_bank_new", &[I64, I64, I64], &[I64]),
    ("zed_rt_frame_bank_push", &[I64, I64, I64, I64], WORD),
    (
        "zed_rt_frame_bank_get_rel",
        &[I64, I64, I64, I64, I32],
        WORD,
    ),
    (
        "zed_rt_frame_bank_get_abs",
        &[I64, I64, I64, I64, I32],
        WORD,
    ),
    ("zed_rt_frame_bank_free", &[I64, I64], &[]),
    ("zed_rt_pvec_patch", PATCH_ARGS, WORD),
    ("zed_rt_pvec_splice", PATCH_ARGS, WORD),
    ("zed_rt_pmap_patch", PATCH_ARGS, WORD),
    ("zed_rt_wavefront_hyperplane_run", WF_HYP_ARGS, &[I64]),
    ("zed_rt_wavefront_grid_2d_run", WF_GRID_ARGS, &[I64]),
    ("zed_rt_wavefront_stencil_1d_run", WF_STENCIL_ARGS, &[I64]),
    ("zed_rt_wavefront_edit_distance", &[I64; 5], &[I64]),
    ("zed_rt_wavefront_tiled_2d_run", WF_TILED_2D_ARGS, &[I64]),
    (
        "zed_rt_wavefront_tiled_edit_distance",
        WF_TILED_EDIT_ARGS,
        &[I64],
    ),
    ("zed_rt_wavefront_tiled_2d_family_run", &[I64, I64], &[I64]),
];

/// Registers all `abi_gen` symbols into a Cranelift [`JITBuilder`].
pub(crate) fn register_gen_rt_symbols(builder: &mut JITBuilder) {
    macro_rules! reg {
        ($($sym:ident),* $(,)?) => {
            $( builder.symbol(stringify!($sym), abi::$sym as *const u8); )*
        };
    }
    reg!(
        zed_rt_frame_ring_new,
        zed_rt_frame_ring_push,
        zed_rt_frame_ring_push_sentinel,
        zed_rt_frame_ring_get_rel,
        zed_rt_frame_ring_get_abs,
        zed_rt_frame_ring_len,
        zed_rt_frame_ring_retained,
        zed_rt_frame_ring_snapshot,
        zed_rt_frame_ring_free,
        zed_rt_frame_bank_new,
        zed_rt_frame_bank_push,
        zed_rt_frame_bank_get_rel,
        zed_rt_frame_bank_get_abs,
        zed_rt_frame_bank_free,
        zed_rt_pvec_patch,
        zed_rt_pvec_splice,
        zed_rt_pmap_patch,
        zed_rt_wavefront_hyperplane_run,
        zed_rt_wavefront_grid_2d_run,
        zed_rt_wavefront_stencil_1d_run,
        zed_rt_wavefront_edit_distance,
        zed_rt_wavefront_tiled_2d_run,
        zed_rt_wavefront_tiled_edit_distance,
        zed_rt_wavefront_tiled_2d_family_run,
    );
}

/// Declares all `abi_gen` runtime C-ABI imports inside `module`.
pub(crate) fn declare_gen_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<GenRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(GEN_DECL_SPECS.len());
    for &(name, params, rets) in GEN_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(GenRtSymbols {
        frame_ring_new: ids[0],
        frame_ring_push: ids[1],
        frame_ring_push_sentinel: ids[2],
        frame_ring_get_rel: ids[3],
        frame_ring_get_abs: ids[4],
        frame_ring_len: ids[5],
        frame_ring_retained: ids[6],
        frame_ring_snapshot: ids[7],
        frame_ring_free: ids[8],
        frame_bank_new: ids[9],
        frame_bank_push: ids[10],
        frame_bank_get_rel: ids[11],
        frame_bank_get_abs: ids[12],
        frame_bank_free: ids[13],
        pvec_patch: ids[14],
        pvec_splice: ids[15],
        pmap_patch: ids[16],
        wf_hyperplane_run: ids[17],
        wf_grid_2d_run: ids[18],
        wf_stencil_1d_run: ids[19],
        wf_edit_distance: ids[20],
        wf_tiled_2d_run: ids[21],
        wf_tiled_edit_distance: ids[22],
        wf_tiled_2d_family_run: ids[23],
    })
}
