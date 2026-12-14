//! Target-parameterized C ABI parameter and return value passing classification
//! across System V AMD64, AArch64 AAPCS64, Win64, Wasm32, RV32IM, and Cortex-M
//! (`design/05-06 §2`, `R7-03a/c-layout`).

#![forbid(unsafe_code)]

use super::classify_targets::{
    RegAllocator, classify_param, classify_sysv_eightbytes, is_aggregate, is_sysv_x87_return,
    is_wasm_single_scalar_agg,
};
use super::layout::LayoutCache;
use super::target::{CAbiTarget, align_up_checked};
use super::types::{CFnPtrSig, CLayoutError, CPrim, CType, CTypeArena, CTypeId};

/// Per-eightbyte or register-bank ABI class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AbiRegClass {
    /// Empty / padding only (neutral element of System V eightbyte merging).
    NoClass,
    /// Passed in general-purpose integer register.
    Integer,
    /// Passed in floating-point / SIMD register.
    Sse,
    /// Passed in caller/callee stack memory.
    Memory,
}

impl AbiRegClass {
    /// Stable discriminant tag for canonical BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::NoClass => 0,
            Self::Integer => 1,
            Self::Sse => 2,
            Self::Memory => 3,
        }
    }

    /// System V AMD64 psABI §3.2.3 eightbyte merge lattice.
    #[inline]
    #[must_use]
    pub const fn merge_sysv(self, other: Self) -> Self {
        match (self, other) {
            (Self::NoClass, x) | (x, Self::NoClass) => x,
            (Self::Memory, _) | (_, Self::Memory) => Self::Memory,
            (Self::Integer, _) | (_, Self::Integer) => Self::Integer,
            (Self::Sse, Self::Sse) => Self::Sse,
        }
    }
}

/// Calling-convention lowering disposition for a single parameter.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ParamPassing {
    /// Passed directly in one or more hardware argument registers.
    DirectRegs {
        /// Register bank per register slot (`Integer` or `Sse`).
        classes: Vec<AbiRegClass>,
        /// Zero-based register indices allocated in each bank.
        reg_indices: Vec<u8>,
    },
    /// Passed indirectly by pointer to a caller-allocated buffer.
    IndirectByPtr {
        /// Argument register carrying the hidden pointer (`None` if on stack or Wasm32 linear memory).
        reg_index: Option<u8>,
    },
    /// Passed by value directly on the call stack.
    StackMemory {
        /// Stack byte offset relative to the outgoing argument area.
        offset: u64,
        /// Byte size copied onto stack.
        size: u64,
        /// Alignment applied on stack.
        align: u64,
    },
    /// Passed split across remaining hardware argument registers and the start of the call stack
    /// (RV32ILP32 `a7` + stack and Cortex-M AAPCS32 rule C.5).
    SplitRegStack {
        /// Register bank per leading hardware register slot.
        classes: Vec<AbiRegClass>,
        /// Zero-based hardware register indices carrying the leading words.
        reg_indices: Vec<u8>,
        /// Stack byte offset carrying the trailing bytes.
        stack_offset: u64,
        /// Trailing byte count placed on the stack.
        stack_bytes: u64,
    },
    /// Direct WebAssembly scalar parameter.
    WasmScalar,
    /// Zero-sized parameter (C11 empty struct) requiring zero registers or stack bytes.
    ZeroSized,
}

/// Calling-convention lowering disposition for a function return value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ReturnPassing {
    /// `void` or C11 zero-sized return (no value registers).
    Void,
    /// Returned directly in return registers.
    DirectRegs {
        /// Register classes in order.
        classes: Vec<AbiRegClass>,
    },
    /// Returned via hidden caller-allocated `sret` pointer.
    IndirectSret {
        /// `true` iff the hidden `sret` pointer consumes the first integer argument slot.
        consumes_int_arg_reg: bool,
    },
    /// Direct WebAssembly scalar return value.
    WasmScalar,
    /// Returned on the x87 FPU stack in `st(0)` (System V AMD64 `long double`; never consumes `%rdi`).
    X87St0,
}

/// Solved ABI plan for one parameter.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParamAbiPlan {
    /// Parameter C type handle.
    pub ty: CTypeId,
    /// Byte size of the parameter type.
    pub size: u64,
    /// Alignment of the parameter type.
    pub align: u64,
    /// Passing mechanism.
    pub passing: ParamPassing,
}

/// Complete target calling-convention plan for a [`CFnPtrSig`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CallAbiPlan {
    /// Target psABI used to classify this call.
    pub target: CAbiTarget,
    /// Return value passing plan.
    pub ret: ReturnPassing,
    /// Per-parameter passing plans in declaration order.
    pub params: Vec<ParamAbiPlan>,
    /// Caller-allocated shadow/home space in bytes (`32` on Win64, `0` elsewhere).
    pub shadow_space_bytes: u64,
    /// Total outgoing stack argument area bytes (aligned to target `stack_align`).
    pub stack_arg_bytes: u64,
    /// Whether the signature is C variadic.
    pub variadic: bool,
}

/// Classifies return and parameter passing for `sig` using layouts in `cache`.
pub fn classify_call_abi(
    arena: &CTypeArena,
    cache: &mut LayoutCache,
    sig: &CFnPtrSig,
) -> Result<CallAbiPlan, CLayoutError> {
    let spec = cache.spec();
    let mut regs = RegAllocator::default();
    let ret = classify_return(arena, cache, sig.ret)?;
    if let ReturnPassing::IndirectSret {
        consumes_int_arg_reg: true,
    } = ret
    {
        regs.int_used = 1;
        regs.win_slot = 1;
    }

    let mut params = Vec::with_capacity(sig.params.len());
    for &pid in &sig.params {
        let layout = cache.solve_type(arena, pid)?.clone();
        let passing = classify_param(arena, cache, pid, &layout, sig.variadic, &mut regs)?;
        params.push(ParamAbiPlan {
            ty: pid,
            size: layout.size,
            align: layout.align,
            passing,
        });
    }

    let Some(stack_arg_bytes) = align_up_checked(regs.stack_offset, spec.stack_align) else {
        return Err(CLayoutError::SizeOverflow {
            context: "total stack argument area".to_owned(),
        });
    };

    Ok(CallAbiPlan {
        target: spec.target,
        ret,
        params,
        shadow_space_bytes: spec.shadow_space_bytes,
        stack_arg_bytes,
        variadic: sig.variadic,
    })
}

fn classify_return(
    arena: &CTypeArena,
    cache: &mut LayoutCache,
    ret_id: CTypeId,
) -> Result<ReturnPassing, CLayoutError> {
    if matches!(arena.get(ret_id), Some(CType::Prim(CPrim::Void))) {
        return Ok(ReturnPassing::Void);
    }
    let layout = cache.solve_type(arena, ret_id)?.clone();
    if layout.is_zero_sized {
        return Ok(ReturnPassing::Void);
    }
    let is_agg = is_aggregate(arena.get(ret_id));
    Ok(match cache.spec().target {
        CAbiTarget::SysVAmd64 => {
            if is_sysv_x87_return(arena, cache, ret_id, &layout) {
                ReturnPassing::X87St0
            } else {
                let classes = classify_sysv_eightbytes(arena, cache, ret_id, &layout);
                if classes.contains(&AbiRegClass::Memory) {
                    ReturnPassing::IndirectSret {
                        consumes_int_arg_reg: true,
                    }
                } else {
                    ReturnPassing::DirectRegs { classes }
                }
            }
        }
        CAbiTarget::Aarch64Aapcs64 | CAbiTarget::Aarch64Apple | CAbiTarget::Aarch64Windows => {
            classify_aapcs64_return(arena.get(ret_id), &layout)
        }
        CAbiTarget::Win64 => classify_win64_return(arena.get(ret_id), is_agg, &layout),
        CAbiTarget::Wasm32 => {
            if is_agg && !is_wasm_single_scalar_agg(arena, cache, ret_id) {
                ReturnPassing::IndirectSret {
                    consumes_int_arg_reg: false,
                }
            } else {
                ReturnPassing::WasmScalar
            }
        }
        CAbiTarget::Rv32Im => classify_ilp32_return(is_agg, layout.size, true),
        CAbiTarget::CortexM => classify_ilp32_return(is_agg, layout.size, false),
    })
}

fn classify_aapcs64_return(
    ty: Option<&CType>,
    layout: &super::layout::TypeLayout,
) -> ReturnPassing {
    if matches!(ty, Some(CType::Prim(CPrim::LongDouble))) {
        return ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse],
        };
    }
    if let Some(hfa) = layout.hfa {
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse; usize::from(hfa.count)],
        }
    } else if layout.size <= 16 {
        let regs = if layout.size <= 8 { 1 } else { 2 };
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer; regs],
        }
    } else {
        ReturnPassing::IndirectSret {
            consumes_int_arg_reg: false,
        }
    }
}

fn classify_win64_return(
    ty: Option<&CType>,
    is_agg: bool,
    layout: &super::layout::TypeLayout,
) -> ReturnPassing {
    if !is_agg
        && matches!(
            ty,
            Some(CType::Prim(CPrim::F32 | CPrim::F64 | CPrim::LongDouble))
        )
    {
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse],
        }
    } else if matches!(layout.size, 1 | 2 | 4 | 8) {
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer],
        }
    } else {
        ReturnPassing::IndirectSret {
            consumes_int_arg_reg: true,
        }
    }
}

fn classify_ilp32_return(is_agg: bool, size: u64, agg_fits_two_regs: bool) -> ReturnPassing {
    let fits_direct = if agg_fits_two_regs {
        size <= 8
    } else {
        size <= 4 || (!is_agg && size <= 8)
    };
    if fits_direct {
        let regs = if size <= 4 { 1 } else { 2 };
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer; regs],
        }
    } else {
        ReturnPassing::IndirectSret {
            consumes_int_arg_reg: true,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c_abi::{AbiStandard, CFieldDef, LayoutAttr};

    #[test]
    fn target_classifier_defensive_edges_fail_closed() {
        let mut arena = CTypeArena::new();
        let zst = arena.c_struct("Zst", vec![], LayoutAttr::DEFAULT);
        let u32_ty = arena.prim(CPrim::U32);
        let arr2 = arena.array(u32_ty, 2);
        let wrap = arena.c_struct(
            "Wrap",
            vec![CFieldDef::new("x", u32_ty)],
            LayoutAttr::DEFAULT,
        );
        let mut cache = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
        let zst_lay = cache.solve_type(&arena, zst).ok().cloned();
        let Some(zst_lay) = zst_lay else {
            return;
        };
        let empty = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
        let bogus = CTypeId(999);
        assert!(!is_wasm_single_scalar_agg(&arena, &empty, bogus));
        assert!(!is_wasm_single_scalar_agg(&arena, &cache, zst));
        assert!(!is_wasm_single_scalar_agg(&arena, &empty, wrap));

        let mut lay16 = zst_lay.clone();
        lay16.size = 16;
        lay16.is_zero_sized = false;
        assert!(!is_sysv_x87_return(&arena, &empty, bogus, &lay16));
        assert_eq!(
            classify_sysv_eightbytes(&arena, &empty, bogus, &lay16),
            vec![AbiRegClass::Memory]
        );
        let mut arr_cache = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
        if let Ok(arr_lay) = arr_cache.solve_type(&arena, arr2).cloned() {
            assert_eq!(
                classify_sysv_eightbytes(&arena, &empty, arr2, &arr_lay),
                vec![AbiRegClass::Memory]
            );
        }
    }
}
