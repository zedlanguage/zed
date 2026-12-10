//! Cranelift C-ABI symbol declarations and JIT registrations for the
//! capability-gated hardware PMU and heap-allocation port (`R8-00/pmu-port`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;

use crate::CodegenError;
use crate::abi_map::make_sig;

/// Declared Cranelift `FuncId` handles for `zed_rt_pmu_*` and `zed_rt_heap_*` symbols.
#[derive(Clone, Copy, Debug)]
pub struct PmuRtSymbols {
    /// `zed_rt_pmu_open(ctx) -> Word`
    pub pmu_open: ClifFuncId,
    /// `zed_rt_pmu_start(ctx, handle) -> Word`
    pub pmu_start: ClifFuncId,
    /// `zed_rt_pmu_stop_read(ctx, handle) -> Word`
    pub pmu_stop_read: ClifFuncId,
    /// `zed_rt_pmu_close(ctx, handle) -> Word`
    pub pmu_close: ClifFuncId,
    /// `zed_rt_heap_alloc_bytes(ctx) -> Word`
    pub heap_alloc_bytes: ClifFuncId,
    /// `zed_rt_heap_live_objects(ctx) -> Word`
    pub heap_live_objects: ClifFuncId,
}

const I64: Type = types::I64;
const WORD: &[Type] = &[I64, I64];

const PMU_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_rt_pmu_open", &[I64], WORD),
    ("zed_rt_pmu_start", &[I64, I64, I64], WORD),
    ("zed_rt_pmu_stop_read", &[I64, I64, I64], WORD),
    ("zed_rt_pmu_close", &[I64, I64, I64], WORD),
    ("zed_rt_heap_alloc_bytes", &[I64], WORD),
    ("zed_rt_heap_live_objects", &[I64], WORD),
];

/// Registers all six `zed_rt_pmu_*` / `zed_rt_heap_*` symbols into `builder` for Cranelift JIT.
pub fn register_pmu_rt_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        ("zed_rt_pmu_open", abi::zed_rt_pmu_open as *const u8),
        ("zed_rt_pmu_start", abi::zed_rt_pmu_start as *const u8),
        (
            "zed_rt_pmu_stop_read",
            abi::zed_rt_pmu_stop_read as *const u8,
        ),
        ("zed_rt_pmu_close", abi::zed_rt_pmu_close as *const u8),
        (
            "zed_rt_heap_alloc_bytes",
            abi::zed_rt_heap_alloc_bytes as *const u8,
        ),
        (
            "zed_rt_heap_live_objects",
            abi::zed_rt_heap_live_objects as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all six `zed_rt_pmu_*` / `zed_rt_heap_*` C-ABI symbols in `module`.
pub fn declare_pmu_rt_symbols<M: Module>(module: &mut M) -> Result<PmuRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(PMU_DECL_SPECS.len());
    for &(name, params, rets) in PMU_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(PmuRtSymbols {
        pmu_open: ids[0],
        pmu_start: ids[1],
        pmu_stop_read: ids[2],
        pmu_close: ids[3],
        heap_alloc_bytes: ids[4],
        heap_live_objects: ids[5],
    })
}
