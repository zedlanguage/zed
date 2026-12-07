//! Canonical C11/C++11 `_Static_assert` generator, explicit-padding C header
//! declaration emitter, and framed BLAKE3 ABI layout/call digests
//! (`design/05-06 §9.1`, `R7-03a/c-layout`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};

use super::classify::{CallAbiPlan, ParamPassing, ReturnPassing};
use super::emit_decl::c_type_reference;
use super::layout::{LayoutCache, TypeLayout};
use super::target::AbiStandard;
use super::types::{CFieldDef, CLayoutError, CPrim, CType, CTypeArena, CTypeId, LayoutAttr};

pub use super::emit_decl::{emit_c_declarator, emit_c_type_decl};

/// Framed BLAKE3 domain tag for [`compute_type_abi_digest`].
pub const C_ABI_LAYOUT_HASH_DOMAIN: &str = "zed.codegen.c_abi.layout.v1";

/// Framed BLAKE3 domain tag for [`compute_call_abi_digest`].
pub const C_ABI_CALL_HASH_DOMAIN: &str = "zed.codegen.c_abi.call.v1";

/// Emits canonical C11 (`_Static_assert`, `_Alignof`) or C++11 (`static_assert`,
/// `alignof`) `sizeof`, `alignof`, and per-field `offsetof` assertions for `tid`.
///
/// Note: C/C++ forbids `offsetof` on bit-fields; bit-field entries emit an
/// informative comment recording their exact storage-unit byte offset and bit
/// range while keeping every emitted assertion valid ISO C11/C++11.
pub fn emit_static_asserts(
    arena: &CTypeArena,
    cache: &LayoutCache,
    tid: CTypeId,
) -> Result<String, CLayoutError> {
    let ty = arena.get(tid).ok_or(CLayoutError::UnknownTypeId(tid))?;
    let layout = cache.get(tid).ok_or(CLayoutError::UnknownTypeId(tid))?;
    let (assert_kw, align_kw) = match cache.standard() {
        AbiStandard::C11 => ("_Static_assert", "_Alignof"),
        AbiStandard::Cpp11 => ("static_assert", "alignof"),
    };
    let c_type = c_type_reference(arena, tid, cache.standard());
    let label = type_short_name(ty);
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{assert_kw}(sizeof({c_type}) == {}, \"zed c_abi sizeof mismatch for {label}\");",
        layout.size
    );
    let _ = writeln!(
        out,
        "{assert_kw}({align_kw}({c_type}) == {}, \"zed c_abi alignof mismatch for {label}\");",
        layout.align
    );

    match ty {
        CType::Struct(_) => {
            for f in &layout.fields {
                if let Some(bf) = f.bit_field {
                    let _ = writeln!(
                        out,
                        "/* bit-field {label}.{}: unit_offset={}, bit_offset={}, bits={} */",
                        f.name, f.offset, bf.bit_offset, bf.bit_width
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "{assert_kw}(offsetof({c_type}, {}) == {}, \"zed c_abi offsetof mismatch for {label}.{}\");",
                        f.name, f.offset, f.name
                    );
                }
            }
        }
        CType::TaggedUnion(_) => {
            let _ = writeln!(
                out,
                "{assert_kw}(offsetof({c_type}, tag) == 0, \"zed c_abi offsetof mismatch for {label}.tag\");"
            );
            if let Some(p_off) = layout.payload_offset {
                let _ = writeln!(
                    out,
                    "{assert_kw}(offsetof({c_type}, payload) == {p_off}, \"zed c_abi offsetof mismatch for {label}.payload\");"
                );
            }
        }
        _ => {}
    }
    Ok(out)
}

/// Emits the C header `#define <PREFIX>_ABI_HASH "<64-hex>"` macro (`design/05-06 §9.1(3)`).
#[must_use]
pub fn emit_abi_hash_define(prefix: &str, digest: Digest) -> String {
    format!("#define {prefix}_ABI_HASH \"{}\"\n", digest.to_hex())
}

/// Computes the deterministic canonical BLAKE3 ABI layout digest for `tid`
/// under `cache`'s `(target, standard)` profile.
///
/// Strictly iterative `O(V + E)` with cycle-safe back-references across
/// pointer pointees and function-pointer signatures; sensitive to target,
/// standard, size, align, padding, field names, offsets, bit-fields,
/// endianness, tags, pointee types, and nested signatures.
pub fn compute_type_abi_digest(
    arena: &CTypeArena,
    cache: &LayoutCache,
    tid: CTypeId,
) -> Result<Digest, CLayoutError> {
    let mut h = Hasher::new(Domain::Type);
    h.write_str(C_ABI_LAYOUT_HASH_DOMAIN);
    h.write_u8(cache.spec().target.tag());
    h.write_u8(cache.standard().tag());
    h.write_u8(cache.spec().endianness.tag());
    hash_type_tree_iter(&mut h, arena, cache, tid, false)?;
    Ok(h.finish())
}

/// Computes the deterministic canonical BLAKE3 ABI digest for a complete
/// [`CallAbiPlan`] including every parameter/return type layout, passing mode,
/// and deep pointee / callback signature structure.
pub fn compute_call_abi_digest(
    arena: &CTypeArena,
    cache: &LayoutCache,
    ret_ty: CTypeId,
    plan: &CallAbiPlan,
) -> Result<Digest, CLayoutError> {
    let mut h = Hasher::new(Domain::Type);
    h.write_str(C_ABI_CALL_HASH_DOMAIN);
    h.write_u8(plan.target.tag());
    h.write_u8(cache.standard().tag());
    h.write_u64(plan.shadow_space_bytes);
    h.write_u64(plan.stack_arg_bytes);
    h.write_bool(plan.variadic);
    hash_return_passing(&mut h, &plan.ret);
    if matches!(arena.get(ret_ty), Some(CType::Prim(CPrim::Void))) {
        h.write_tag(10);
    } else {
        hash_type_tree_iter(&mut h, arena, cache, ret_ty, false)?;
    }
    h.write_u64(plan.params.len() as u64);
    for p in &plan.params {
        h.write_u64(p.size);
        h.write_u64(p.align);
        hash_param_passing(&mut h, &p.passing);
        hash_type_tree_iter(&mut h, arena, cache, p.ty, false)?;
    }
    Ok(h.finish())
}

fn hash_type_tree_iter(
    h: &mut Hasher,
    arena: &CTypeArena,
    cache: &LayoutCache,
    root: CTypeId,
    root_behind_ptr: bool,
) -> Result<(), CLayoutError> {
    let mut visited: FastHashMap<CTypeId, u32> = FastHashMap::default();
    let mut stack: Vec<(CTypeId, bool)> = vec![(root, root_behind_ptr)];
    while let Some((tid, behind_ptr)) = stack.pop() {
        if let Some(&back_id) = visited.get(&tid) {
            h.write_tag(0xFF);
            h.write_u32(back_id);
            continue;
        }
        let ord = visited.len() as u32;
        visited.insert(tid, ord);
        h.write_tag(0xFE);
        h.write_u32(ord);

        let ty = arena.get(tid).ok_or(CLayoutError::UnknownTypeId(tid))?;
        if behind_ptr {
            match ty {
                CType::Prim(CPrim::Void) => {
                    h.write_tag(10);
                    continue;
                }
                CType::Opaque { name } => {
                    h.write_tag(9);
                    h.write_str(name);
                    continue;
                }
                _ => {}
            }
        }
        let layout_opt = cache.get(tid);
        if layout_opt.is_none() && !behind_ptr {
            return Err(CLayoutError::UnknownTypeId(tid));
        }
        h.write_option(layout_opt, hash_layout_header);
        hash_type_node(h, ty, layout_opt, behind_ptr, &mut stack)?;
    }
    Ok(())
}

fn hash_type_node(
    h: &mut Hasher,
    ty: &CType,
    layout_opt: Option<&TypeLayout>,
    behind_ptr: bool,
    stack: &mut Vec<(CTypeId, bool)>,
) -> Result<(), CLayoutError> {
    match ty {
        CType::Prim(p) => {
            h.write_tag(1);
            h.write_u8(p.tag());
        }
        CType::Pointer {
            pointee,
            is_const,
            nullable,
        } => {
            h.write_tag(2);
            h.write_bool(*is_const);
            h.write_bool(*nullable);
            stack.push((*pointee, true));
        }
        CType::FnPtr(sig) => {
            h.write_tag(3);
            h.write_bool(sig.variadic);
            h.write_u64(sig.params.len() as u64);
            for &p in sig.params.iter().rev() {
                stack.push((p, true));
            }
            stack.push((sig.ret, true));
        }
        CType::Array { elem, len } => {
            h.write_tag(4);
            h.write_u64(*len);
            stack.push((*elem, behind_ptr));
        }
        CType::Enum(def) => hash_enum_def(h, def),
        CType::Struct(def) => {
            h.write_tag(6);
            h.write_str(&def.name);
            hash_layout_attr(h, def.attr);
            hash_member_defs(h, &def.fields, layout_opt, behind_ptr, stack);
        }
        CType::Union(def) => {
            h.write_tag(7);
            h.write_str(&def.name);
            hash_layout_attr(h, def.attr);
            hash_member_defs(h, &def.fields, layout_opt, behind_ptr, stack);
        }
        CType::TaggedUnion(def) => hash_tagged_def(h, def, layout_opt, behind_ptr, stack),
        CType::Opaque { name } => {
            return Err(CLayoutError::OpaqueByValue { name: name.clone() });
        }
    }
    Ok(())
}

fn hash_layout_attr(h: &mut Hasher, attr: LayoutAttr) {
    h.write_option(attr.pack.as_ref(), |h, &p| h.write_u32(p));
    h.write_option(attr.min_align.as_ref(), |h, &a| h.write_u32(a));
}

fn hash_member_defs(
    h: &mut Hasher,
    defs: &[CFieldDef],
    layout_opt: Option<&TypeLayout>,
    behind_ptr: bool,
    stack: &mut Vec<(CTypeId, bool)>,
) {
    h.write_u64(defs.len() as u64);
    for f in defs {
        h.write_str(&f.name);
        h.write_u8(f.endian.tag());
        h.write_option(f.explicit_offset.as_ref(), |h, &o| h.write_u64(o));
        h.write_option(f.explicit_align.as_ref(), |h, &a| h.write_u32(a));
        h.write_option(f.bit_width.as_ref(), |h, &b| h.write_u8(b));
    }
    if let Some(layout) = layout_opt {
        for f in layout.fields.iter().rev() {
            stack.push((f.ty, behind_ptr));
        }
    } else {
        for f in defs.iter().rev() {
            stack.push((f.ty, true));
        }
    }
}

fn hash_enum_def(h: &mut Hasher, def: &super::types::CEnumDef) {
    h.write_tag(5);
    h.write_str(&def.name);
    h.write_u8(def.repr.tag());
    h.write_u64(def.variants.len() as u64);
    for v in &def.variants {
        h.write_str(&v.name);
        h.write_i128(v.value);
    }
}

fn hash_tagged_def(
    h: &mut Hasher,
    def: &super::types::CTaggedUnionDef,
    layout_opt: Option<&TypeLayout>,
    behind_ptr: bool,
    stack: &mut Vec<(CTypeId, bool)>,
) {
    h.write_tag(8);
    h.write_str(&def.name);
    hash_layout_attr(h, def.attr);
    h.write_u8(def.tag_repr.tag());
    h.write_u64(def.variants.len() as u64);
    for v in &def.variants {
        h.write_str(&v.name);
        h.write_i128(v.tag);
        h.write_bool(v.payload.is_some());
    }
    if let Some(layout) = layout_opt {
        for f in layout.fields.iter().rev() {
            stack.push((f.ty, behind_ptr));
        }
    } else {
        for v in def.variants.iter().rev() {
            if let Some(pid) = v.payload {
                stack.push((pid, true));
            }
        }
    }
}

fn hash_layout_header(h: &mut Hasher, layout: &TypeLayout) {
    h.write_u64(layout.size);
    h.write_u64(layout.align);
    h.write_u64(layout.trailing_padding);
    h.write_bool(layout.is_zero_sized);
    h.write_bool(layout.has_unaligned_field);
    h.write_option(layout.hfa.as_ref(), |h, hfa| {
        h.write_u8(hfa.base.tag());
        h.write_u8(hfa.count);
    });
    h.write_slice(&layout.padding_gaps, |h, g| {
        h.write_u64(g.offset);
        h.write_u64(g.size);
    });
    h.write_slice(&layout.fields, |h, f| {
        h.write_str(&f.name);
        h.write_u64(f.offset);
        h.write_u64(f.size);
        h.write_u64(f.align);
        h.write_u8(f.endian.tag());
        h.write_option(f.bit_field.as_ref(), |h, bf| {
            h.write_u8(bf.bit_offset);
            h.write_u8(bf.bit_width);
            h.write_u64(bf.storage_unit_bytes);
        });
    });
}

fn hash_return_passing(h: &mut Hasher, ret: &ReturnPassing) {
    match ret {
        ReturnPassing::Void => h.write_tag(1),
        ReturnPassing::DirectRegs { classes } => {
            h.write_tag(2);
            h.write_slice(classes, |h, c| h.write_u8(c.tag()));
        }
        ReturnPassing::IndirectSret {
            consumes_int_arg_reg,
        } => {
            h.write_tag(3);
            h.write_bool(*consumes_int_arg_reg);
        }
        ReturnPassing::WasmScalar => h.write_tag(4),
        ReturnPassing::X87St0 => h.write_tag(5),
    }
}

fn hash_param_passing(h: &mut Hasher, passing: &ParamPassing) {
    match passing {
        ParamPassing::DirectRegs {
            classes,
            reg_indices,
        } => {
            h.write_tag(1);
            h.write_slice(classes, |h, c| h.write_u8(c.tag()));
            h.write_slice(reg_indices, |h, &r| h.write_u8(r));
        }
        ParamPassing::IndirectByPtr { reg_index } => {
            h.write_tag(2);
            h.write_option(reg_index.as_ref(), |h, &r| h.write_u8(r));
        }
        ParamPassing::StackMemory {
            offset,
            size,
            align,
        } => {
            h.write_tag(3);
            h.write_u64(*offset);
            h.write_u64(*size);
            h.write_u64(*align);
        }
        ParamPassing::SplitRegStack {
            classes,
            reg_indices,
            stack_offset,
            stack_bytes,
        } => {
            h.write_tag(6);
            h.write_slice(classes, |h, c| h.write_u8(c.tag()));
            h.write_slice(reg_indices, |h, &r| h.write_u8(r));
            h.write_u64(*stack_offset);
            h.write_u64(*stack_bytes);
        }
        ParamPassing::WasmScalar => h.write_tag(4),
        ParamPassing::ZeroSized => h.write_tag(5),
    }
}

fn type_short_name(ty: &CType) -> String {
    match ty {
        CType::Struct(s) => s.name.clone(),
        CType::Union(u) => u.name.clone(),
        CType::TaggedUnion(t) => t.name.clone(),
        CType::Enum(e) => e.name.clone(),
        CType::Prim(p) => p.c_name().to_owned(),
        CType::Pointer { .. } => "ptr".to_owned(),
        CType::FnPtr(_) => "fn_ptr".to_owned(),
        CType::Array { len, .. } => format!("array[{len}]"),
        CType::Opaque { name } => name.clone(),
    }
}
