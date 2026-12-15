//! Per-target parameter register allocators and iterative System V AMD64
//! eightbyte classification for [`super::classify`].

#![forbid(unsafe_code)]

use super::classify::{AbiRegClass, ParamPassing};
use super::layout::{LayoutCache, TypeLayout};
use super::target::{CAbiTarget, align_up_checked};
use super::types::{CLayoutError, CPrim, CType, CTypeArena, CTypeId};

#[derive(Default)]
pub(super) struct RegAllocator {
    pub(super) int_used: u8,
    pub(super) fp_used: u8,
    pub(super) win_slot: u8,
    pub(super) stack_offset: u64,
}

impl RegAllocator {
    fn alloc_stack(&mut self, size: u64, align: u64, slot_min: u64) -> Result<u64, CLayoutError> {
        let eff_align = align.max(slot_min);
        let Some(off) = align_up_checked(self.stack_offset, eff_align) else {
            return Err(CLayoutError::SizeOverflow {
                context: "stack argument area".to_owned(),
            });
        };
        let Some(padded_size) = align_up_checked(size, slot_min) else {
            return Err(CLayoutError::SizeOverflow {
                context: "stack argument size".to_owned(),
            });
        };
        let Some(next) = off.checked_add(padded_size) else {
            return Err(CLayoutError::SizeOverflow {
                context: "stack argument end".to_owned(),
            });
        };
        self.stack_offset = next;
        Ok(off)
    }
}

pub(super) fn is_aggregate(ty: Option<&CType>) -> bool {
    matches!(
        ty,
        Some(CType::Struct(_) | CType::Union(_) | CType::TaggedUnion(_) | CType::Array { .. })
    )
}

pub(super) fn classify_param(
    arena: &CTypeArena,
    cache: &LayoutCache,
    pid: CTypeId,
    layout: &TypeLayout,
    variadic: bool,
    regs: &mut RegAllocator,
) -> Result<ParamPassing, CLayoutError> {
    if layout.is_zero_sized {
        return Ok(ParamPassing::ZeroSized);
    }
    let spec = cache.spec();
    let is_agg = is_aggregate(arena.get(pid));
    match spec.target {
        CAbiTarget::SysVAmd64 => classify_sysv_param(arena, cache, pid, layout, regs),
        CAbiTarget::Aarch64Aapcs64 => classify_arm64_param(arena.get(pid), layout, 8, true, regs),
        CAbiTarget::Aarch64Apple => classify_arm64_param(arena.get(pid), layout, 1, true, regs),
        CAbiTarget::Aarch64Windows => {
            classify_arm64_param(arena.get(pid), layout, 8, !variadic, regs)
        }
        CAbiTarget::Win64 => classify_win64_param(arena.get(pid), is_agg, layout, regs),
        CAbiTarget::Wasm32 => {
            if is_agg && !is_wasm_single_scalar_agg(arena, cache, pid) {
                Ok(ParamPassing::IndirectByPtr { reg_index: None })
            } else {
                Ok(ParamPassing::WasmScalar)
            }
        }
        CAbiTarget::Rv32Im => classify_rv32_param(layout, regs),
        CAbiTarget::CortexM => classify_cortex_m_param(layout, regs),
    }
}

fn classify_sysv_param(
    arena: &CTypeArena,
    cache: &LayoutCache,
    pid: CTypeId,
    layout: &TypeLayout,
    regs: &mut RegAllocator,
) -> Result<ParamPassing, CLayoutError> {
    let spec = cache.spec();
    let classes = classify_sysv_eightbytes(arena, cache, pid, layout);
    if !classes.contains(&AbiRegClass::Memory) {
        let need_int = classes
            .iter()
            .filter(|&&c| c == AbiRegClass::Integer)
            .count() as u8;
        let need_fp = classes.iter().filter(|&&c| c == AbiRegClass::Sse).count() as u8;
        if regs.int_used + need_int <= spec.int_arg_regs
            && regs.fp_used + need_fp <= spec.fp_arg_regs
        {
            let mut reg_indices = Vec::with_capacity(classes.len());
            for &c in &classes {
                if c == AbiRegClass::Integer {
                    reg_indices.push(regs.int_used);
                    regs.int_used += 1;
                } else {
                    reg_indices.push(regs.fp_used);
                    regs.fp_used += 1;
                }
            }
            return Ok(ParamPassing::DirectRegs {
                classes,
                reg_indices,
            });
        }
    }
    let offset = regs.alloc_stack(layout.size, layout.align, 8)?;
    Ok(ParamPassing::StackMemory {
        offset,
        size: layout.size,
        align: layout.align.max(8),
    })
}

fn classify_arm64_param(
    ty: Option<&CType>,
    layout: &TypeLayout,
    slot_min: u64,
    allow_fp_regs: bool,
    regs: &mut RegAllocator,
) -> Result<ParamPassing, CLayoutError> {
    if allow_fp_regs && matches!(ty, Some(CType::Prim(CPrim::LongDouble))) {
        if regs.fp_used < 8 {
            let r = regs.fp_used;
            regs.fp_used += 1;
            return Ok(ParamPassing::DirectRegs {
                classes: vec![AbiRegClass::Sse],
                reg_indices: vec![r],
            });
        }
        regs.fp_used = 8;
        let offset = regs.alloc_stack(layout.size, layout.align, slot_min)?;
        return Ok(ParamPassing::StackMemory {
            offset,
            size: layout.size,
            align: layout.align.max(slot_min),
        });
    }
    if allow_fp_regs && let Some(hfa) = layout.hfa {
        let count = hfa.count;
        if regs.fp_used + count <= 8 {
            let start = regs.fp_used;
            regs.fp_used += count;
            return Ok(ParamPassing::DirectRegs {
                classes: vec![AbiRegClass::Sse; usize::from(count)],
                reg_indices: (start..start + count).collect(),
            });
        }
        regs.fp_used = 8;
        let offset = regs.alloc_stack(layout.size, layout.align, slot_min)?;
        return Ok(ParamPassing::StackMemory {
            offset,
            size: layout.size,
            align: layout.align.max(slot_min),
        });
    }
    if layout.size > 16 {
        let reg_index = if regs.int_used < 8 {
            let r = regs.int_used;
            regs.int_used += 1;
            Some(r)
        } else {
            let _ = regs.alloc_stack(8, 8, 8)?;
            None
        };
        return Ok(ParamPassing::IndirectByPtr { reg_index });
    }
    if layout.align >= 16 && regs.int_used % 2 == 1 {
        regs.int_used += 1;
    }
    let need = if layout.size <= 8 { 1 } else { 2 };
    if regs.int_used + need <= 8 {
        let start = regs.int_used;
        regs.int_used += need;
        return Ok(ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer; usize::from(need)],
            reg_indices: (start..start + need).collect(),
        });
    }
    regs.int_used = 8;
    let offset = regs.alloc_stack(layout.size, layout.align, slot_min)?;
    Ok(ParamPassing::StackMemory {
        offset,
        size: layout.size,
        align: layout.align.max(slot_min),
    })
}

fn classify_win64_param(
    ty: Option<&CType>,
    is_agg: bool,
    layout: &TypeLayout,
    regs: &mut RegAllocator,
) -> Result<ParamPassing, CLayoutError> {
    let is_fp_scalar = !is_agg
        && matches!(
            ty,
            Some(CType::Prim(CPrim::F32 | CPrim::F64 | CPrim::LongDouble))
        );
    let fits_by_val = !is_agg || matches!(layout.size, 1 | 2 | 4 | 8);
    if !fits_by_val {
        let reg_index = if regs.win_slot < 4 {
            let r = regs.win_slot;
            regs.win_slot += 1;
            Some(r)
        } else {
            let _ = regs.alloc_stack(8, 8, 8)?;
            None
        };
        return Ok(ParamPassing::IndirectByPtr { reg_index });
    }
    if regs.win_slot < 4 {
        let slot = regs.win_slot;
        regs.win_slot += 1;
        let cls = if is_fp_scalar {
            AbiRegClass::Sse
        } else {
            AbiRegClass::Integer
        };
        return Ok(ParamPassing::DirectRegs {
            classes: vec![cls],
            reg_indices: vec![slot],
        });
    }
    let offset = regs.alloc_stack(8, 8, 8)?;
    Ok(ParamPassing::StackMemory {
        offset,
        size: layout.size,
        align: 8,
    })
}

fn classify_rv32_param(
    layout: &TypeLayout,
    regs: &mut RegAllocator,
) -> Result<ParamPassing, CLayoutError> {
    if layout.size > 8 {
        let reg_index = if regs.int_used < 8 {
            let r = regs.int_used;
            regs.int_used += 1;
            Some(r)
        } else {
            let _ = regs.alloc_stack(4, 4, 4)?;
            None
        };
        return Ok(ParamPassing::IndirectByPtr { reg_index });
    }
    let need = if layout.size <= 4 { 1 } else { 2 };
    if regs.int_used + need <= 8 {
        let start = regs.int_used;
        regs.int_used += need;
        return Ok(ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer; usize::from(need)],
            reg_indices: (start..start + need).collect(),
        });
    }
    if need == 2 && regs.int_used == 7 {
        regs.int_used = 8;
        let stack_offset = regs.alloc_stack(4, 4, 4)?;
        return Ok(ParamPassing::SplitRegStack {
            classes: vec![AbiRegClass::Integer],
            reg_indices: vec![7],
            stack_offset,
            stack_bytes: 4,
        });
    }
    regs.int_used = 8;
    let offset = regs.alloc_stack(layout.size, layout.align, 4)?;
    Ok(ParamPassing::StackMemory {
        offset,
        size: layout.size,
        align: layout.align.max(4),
    })
}

fn classify_cortex_m_param(
    layout: &TypeLayout,
    regs: &mut RegAllocator,
) -> Result<ParamPassing, CLayoutError> {
    if layout.align >= 8 && regs.int_used % 2 == 1 {
        regs.int_used += 1;
    }
    let words = layout.size.div_ceil(4);
    let avail = u64::from(4u8.saturating_sub(regs.int_used));
    if words <= avail {
        let count = words as u8;
        let start = regs.int_used;
        regs.int_used += count;
        return Ok(ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer; usize::from(count)],
            reg_indices: (start..start + count).collect(),
        });
    }
    if regs.int_used < 4 && regs.stack_offset == 0 {
        let start = regs.int_used;
        let reg_words = 4 - start;
        regs.int_used = 4;
        let stack_bytes = layout.size.saturating_sub(u64::from(reg_words) * 4);
        let stack_offset = regs.alloc_stack(stack_bytes, 4, 4)?;
        return Ok(ParamPassing::SplitRegStack {
            classes: vec![AbiRegClass::Integer; usize::from(reg_words)],
            reg_indices: (start..4).collect(),
            stack_offset,
            stack_bytes,
        });
    }
    regs.int_used = 4;
    let offset = regs.alloc_stack(layout.size, layout.align, 4)?;
    Ok(ParamPassing::StackMemory {
        offset,
        size: layout.size,
        align: layout.align.max(4),
    })
}

/// Returns `true` iff `root` is a WebAssembly single-element struct (iteratively
/// unwrapping single non-zero-sized non-bitfield struct fields or 1-element arrays
/// to one non-zero-sized scalar leaf per Clang `WebAssemblyABIInfo`).
pub(super) fn is_wasm_single_scalar_agg(
    arena: &CTypeArena,
    cache: &LayoutCache,
    root: CTypeId,
) -> bool {
    let mut cur = root;
    loop {
        let Some(ty) = arena.get(cur) else {
            return false;
        };
        match ty {
            CType::Struct(def) => {
                let mut single: Option<CTypeId> = None;
                for f in &def.fields {
                    if f.bit_width.is_some() {
                        return false;
                    }
                    let Some(flay) = cache.get(f.ty) else {
                        return false;
                    };
                    if flay.is_zero_sized {
                        continue;
                    }
                    if single.is_some() {
                        return false;
                    }
                    single = Some(f.ty);
                }
                let Some(next) = single else {
                    return false;
                };
                cur = next;
            }
            CType::Array { elem, len } if *len == 1 => cur = *elem,
            CType::Array { .. } | CType::Union(_) | CType::TaggedUnion(_) => return false,
            CType::Prim(_) | CType::Pointer { .. } | CType::FnPtr(_) | CType::Enum(_) => {
                return true;
            }
            CType::Opaque { .. } => return false,
        }
    }
}

/// Returns `true` iff `root` has System V AMD64 psABI §3.2.3 return class `X87` / `X87UP`
/// (`long double` scalar or single-leaf `long double` wrapper `<= 16` bytes), returned in `st(0)`.
pub(super) fn is_sysv_x87_return(
    arena: &CTypeArena,
    cache: &LayoutCache,
    root: CTypeId,
    root_layout: &TypeLayout,
) -> bool {
    if root_layout.size != 16 || root_layout.has_unaligned_field {
        return false;
    }
    let mut stack = vec![root];
    let mut saw_x87 = false;
    while let Some(tid) = stack.pop() {
        let (Some(ty), Some(lay)) = (arena.get(tid), cache.get(tid)) else {
            return false;
        };
        if lay.is_zero_sized {
            continue;
        }
        match ty {
            CType::Prim(CPrim::LongDouble) => saw_x87 = true,
            CType::Struct(_) | CType::Union(_) => {
                for f in &lay.fields {
                    stack.push(f.ty);
                }
            }
            CType::Array { elem, len } if *len == 1 => stack.push(*elem),
            _ => return false,
        }
    }
    saw_x87
}

/// Strictly iterative System V AMD64 eightbyte classifier (`<= 16` bytes -> 1..=2 eightbytes).
pub(super) fn classify_sysv_eightbytes(
    arena: &CTypeArena,
    cache: &LayoutCache,
    root: CTypeId,
    root_layout: &TypeLayout,
) -> Vec<AbiRegClass> {
    if root_layout.size > 16 || root_layout.has_unaligned_field {
        return vec![AbiRegClass::Memory];
    }
    let num_eightbytes = if root_layout.size <= 8 { 1 } else { 2 };
    let mut classes = vec![AbiRegClass::NoClass; num_eightbytes];
    let mut stack: Vec<(CTypeId, u64)> = vec![(root, 0)];

    while let Some((tid, base_off)) = stack.pop() {
        let (Some(ty), Some(lay)) = (arena.get(tid), cache.get(tid)) else {
            return vec![AbiRegClass::Memory];
        };
        match ty {
            CType::Prim(CPrim::LongDouble) | CType::Opaque { .. } => {
                return vec![AbiRegClass::Memory];
            }
            CType::Prim(CPrim::F32 | CPrim::F64) => {
                mark_eightbytes(&mut classes, base_off, lay.size, AbiRegClass::Sse);
            }
            CType::Prim(_) | CType::Pointer { .. } | CType::FnPtr(_) | CType::Enum(_) => {
                mark_eightbytes(&mut classes, base_off, lay.size, AbiRegClass::Integer);
            }
            CType::Array { elem, len } => {
                let Some(e_lay) = cache.get(*elem) else {
                    return vec![AbiRegClass::Memory];
                };
                if e_lay.size == 0 || *len == 0 {
                    continue;
                }
                for idx in 0..*len {
                    stack.push((*elem, base_off + idx * e_lay.size));
                }
            }
            CType::Struct(_) | CType::Union(_) => {
                for f in &lay.fields {
                    if let Some(bf) = f.bit_field {
                        let start_bit = (base_off + f.offset) * 8 + u64::from(bf.bit_offset);
                        let end_byte = (start_bit + u64::from(bf.bit_width)).div_ceil(8);
                        let start_byte = start_bit / 8;
                        mark_eightbytes(
                            &mut classes,
                            start_byte,
                            end_byte.saturating_sub(start_byte),
                            AbiRegClass::Integer,
                        );
                    } else {
                        stack.push((f.ty, base_off + f.offset));
                    }
                }
            }
            CType::TaggedUnion(_) => {
                if let Some(ts) = lay.tag_size {
                    mark_eightbytes(&mut classes, base_off, ts, AbiRegClass::Integer);
                }
                for f in &lay.fields {
                    stack.push((f.ty, base_off + f.offset));
                }
            }
        }
    }

    classes.retain(|&c| c != AbiRegClass::NoClass);
    classes
}

fn mark_eightbytes(classes: &mut [AbiRegClass], start: u64, size: u64, cls: AbiRegClass) {
    if size == 0 {
        return;
    }
    let first = (start / 8) as usize;
    let end = start.saturating_add(size).div_ceil(8) as usize;
    for entry in classes.iter_mut().take(end).skip(first) {
        *entry = entry.merge_sysv(cls);
    }
}
