//! Exact C wrapper ABI classification (`struct <fn>_result` + optional
//! `const struct <fn>_opts *`) and complete framed BLAKE3 manifest hashing
//! (`design/05-06 §§8–9`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};

use crate::c_abi::{
    CFieldDef, CFnPtrSig, CPrim, CType, CTypeArena, CTypeId, CallAbiPlan, LayoutAttr,
    classify_call_abi, compute_call_abi_digest, solve_all_layouts,
};

use super::plan::{
    BoundaryCheckKind, BoundaryCheckStep, EXPORT_MANIFEST_HASH_DOMAIN, ExportedFnPlan, TypeNamePlan,
};
use super::spec::{
    ExportFnSpec, ExportModuleSpec, ExportParamContract, ExportReturnMode, FfiExportError,
};

/// Pre-synthesized wrapper signature and names for one exported function.
pub(super) struct WrapperSigEntry {
    pub(super) opts_struct_name: Option<String>,
    pub(super) result_struct_name: String,
    pub(super) sig: CFnPtrSig,
}

/// Synthesizes the exact C wrapper `<fn>_opts` and `<fn>_result` structs for
/// every exported function in one single `O(V + F)` pass over a local arena
/// clone, solves all layouts once, and returns exact per-function
/// `(CallAbiPlan, Digest)` pairs matching the emitted `<prefix>.h` prototypes.
pub(super) fn classify_all_wrapper_abis(
    arena: &CTypeArena,
    spec: &ExportModuleSpec,
) -> Result<Vec<(WrapperSigEntry, CallAbiPlan, Digest)>, FfiExportError> {
    let mut wrap_arena = arena.clone();
    let t_bool = wrap_arena.prim(CPrim::Bool);
    let t_u32 = wrap_arena.prim(CPrim::U32);
    let t_void = wrap_arena.prim(CPrim::Void);
    let t_void_ptr = wrap_arena.ptr(t_void, false, true);
    let t_size_t = wrap_arena.prim(CPrim::SizeT);
    let t_dlpack_opaque = wrap_arena.opaque("DLManagedTensorVersioned");
    let t_dlpack_ptr = wrap_arena.ptr(t_dlpack_opaque, false, true);

    let mut entries = Vec::with_capacity(spec.functions.len());
    for f in &spec.functions {
        let entry = synthesize_one_wrapper(
            arena,
            &mut wrap_arena,
            f,
            (t_bool, t_u32, t_void_ptr, t_size_t, t_dlpack_ptr),
        );
        entries.push(entry);
    }

    let mut wrap_cache = solve_all_layouts(&wrap_arena, spec.target, spec.standard)?;
    let mut out = Vec::with_capacity(entries.len());
    for entry in entries {
        let call_abi = classify_call_abi(&wrap_arena, &mut wrap_cache, &entry.sig)?;
        let call_digest =
            compute_call_abi_digest(&wrap_arena, &wrap_cache, entry.sig.ret, &call_abi)?;
        out.push((entry, call_abi, call_digest));
    }
    Ok(out)
}

fn synthesize_one_wrapper(
    orig_arena: &CTypeArena,
    wrap_arena: &mut CTypeArena,
    f: &ExportFnSpec,
    prims: (CTypeId, CTypeId, CTypeId, CTypeId, CTypeId),
) -> WrapperSigEntry {
    let (t_bool, t_u32, t_void_ptr, t_size_t, t_dlpack_ptr) = prims;
    let has_defaults = f.params.iter().any(|p| p.has_default);
    let opts_struct_name = has_defaults.then(|| format!("{}_opts", f.c_symbol));
    let result_struct_name = format!("{}_result", f.c_symbol);

    let mut wrapper_params = Vec::with_capacity(f.params.len() + 1);
    let mut opts_fields = Vec::new();
    for p in &f.params {
        if p.has_default {
            opts_fields.push(CFieldDef::new(format!("has_{}", p.name), t_bool));
            opts_fields.push(CFieldDef::new(p.name.clone(), p.c_ty));
        } else {
            wrapper_params.push(p.c_ty);
        }
    }
    if let Some(opts_name) = &opts_struct_name {
        let opts_tid = wrap_arena.c_struct(opts_name.clone(), opts_fields, LayoutAttr::DEFAULT);
        let opts_ptr = wrap_arena.ptr(opts_tid, true, true);
        wrapper_params.push(opts_ptr);
    }

    let mut res_fields = vec![
        CFieldDef::new("tag", t_u32),
        CFieldDef::new("invalid_param_index", t_u32),
    ];
    match &f.ret_mode {
        ExportReturnMode::DirectValue => {
            if !matches!(orig_arena.get(f.ret_c_ty), Some(CType::Prim(CPrim::Void))) {
                res_fields.push(CFieldDef::new("value", f.ret_c_ty));
            }
        }
        ExportReturnMode::ContiguousDagArena => {
            res_fields.push(CFieldDef::new("arena_root", t_void_ptr));
            res_fields.push(CFieldDef::new("arena_bytes", t_size_t));
        }
        ExportReturnMode::DlPackReadOnlyTensor { .. } => {
            res_fields.push(CFieldDef::new("tensor", t_dlpack_ptr));
        }
    }
    let ret_tid = wrap_arena.c_struct(result_struct_name.clone(), res_fields, LayoutAttr::DEFAULT);

    WrapperSigEntry {
        opts_struct_name,
        result_struct_name,
        sig: CFnPtrSig {
            params: wrapper_params,
            ret: ret_tid,
            variadic: false,
        },
    }
}

/// Computes the complete framed BLAKE3 [`ExportManifest::abi_hash`] covering
/// every exported type, opaque forward declaration, function wrapper ABI,
/// parameter name/default/contract (`held(by:)`), return mode (`DLPack` dtype,
/// device, rank, `held(by:)`), failure atoms, and monomorphization bindings.
pub(super) fn compute_manifest_digest(
    spec: &ExportModuleSpec,
    type_plan: &TypeNamePlan,
    functions: &[ExportedFnPlan],
    uses_arena: bool,
    uses_dlpack: bool,
) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str(EXPORT_MANIFEST_HASH_DOMAIN);
    h.write_str(&spec.prefix);
    h.write_str(&spec.version);
    h.write_u8(spec.target.tag());
    h.write_u8(spec.standard.tag());
    h.write_bool(uses_arena);
    h.write_bool(uses_dlpack);
    h.write_u64(type_plan.opaque_names.len() as u64);
    for opq in &type_plan.opaque_names {
        h.write_str(opq);
    }
    h.write_u64(type_plan.ordered_types.len() as u64);
    for t in &type_plan.ordered_types {
        h.write_str(&t.canonical_name);
        h.write_bytes(t.abi_digest.as_bytes());
    }
    h.write_u64(functions.len() as u64);
    for f in functions {
        hash_fn_plan(&mut h, f);
    }
    h.finish()
}

fn hash_fn_plan(h: &mut Hasher, f: &ExportedFnPlan) {
    h.write_str(&f.spec.c_symbol);
    h.write_str(&f.spec.zed_name);
    h.write_u8(f.spec.kind.tag());
    h.write_u8(f.fp_isolation.tag());
    h.write_bytes(f.call_digest.as_bytes());
    h.write_bool(f.needs_arena_return);
    h.write_bool(f.needs_dlpack);
    h.write_str(&f.result_struct_name);
    match &f.opts_struct_name {
        Some(name) => {
            h.write_u8(1);
            h.write_str(name);
        }
        None => h.write_u8(0),
    }
    h.write_u64(f.spec.params.len() as u64);
    for p in &f.spec.params {
        h.write_str(&p.name);
        h.write_bool(p.has_default);
        if let ExportParamContract::HeldTensorInput { held_by, .. } = &p.contract {
            h.write_u8(1);
            if let Some(holder) = held_by {
                h.write_u8(1);
                h.write_str(holder);
            } else {
                h.write_u8(0);
            }
        } else {
            h.write_u8(0);
        }
    }
    hash_return_mode(h, &f.spec.ret_mode);
    h.write_u64(f.boundary_checks.len() as u64);
    for c in &f.boundary_checks {
        h.write_u32(c.param_index);
        h.write_str(&c.param_name);
        h.write_u64(c.field_path.len() as u64);
        for seg in &c.field_path {
            h.write_str(seg);
        }
        hash_boundary_kind(h, &c.kind);
    }
    h.write_u64(f.spec.failure_atoms.len() as u64);
    for a in &f.spec.failure_atoms {
        h.write_str(a);
    }
    h.write_u64(f.spec.monomorph_args.len() as u64);
    for (k, v) in &f.spec.monomorph_args {
        h.write_str(k);
        h.write_str(v);
    }
}

fn hash_return_mode(h: &mut Hasher, mode: &ExportReturnMode) {
    match mode {
        ExportReturnMode::DirectValue => h.write_tag(1),
        ExportReturnMode::ContiguousDagArena => h.write_tag(2),
        ExportReturnMode::DlPackReadOnlyTensor {
            dtype,
            device,
            rank,
            read_only,
            held_by_param,
        } => {
            h.write_tag(3);
            h.write_u8(dtype.code as u8);
            h.write_u8(dtype.bits);
            h.write_u32(u32::from(dtype.lanes));
            h.write_u32(device.device_type as u32);
            h.write_bytes(&device.device_id.to_le_bytes());
            h.write_u32(*rank);
            h.write_bool(*read_only);
            if let Some(holder) = held_by_param {
                h.write_u8(1);
                h.write_str(holder);
            } else {
                h.write_u8(0);
            }
        }
    }
}

fn hash_boundary_kind(h: &mut Hasher, kind: &BoundaryCheckKind) {
    match kind {
        BoundaryCheckKind::Utf8AndTrailingNul => h.write_tag(1),
        BoundaryCheckKind::NonNullIfNonEmpty => h.write_tag(2),
        BoundaryCheckKind::NonNullAndAscendingKeys => h.write_tag(3),
        BoundaryCheckKind::NonNullPairAndAscendingKeys => h.write_tag(4),
        BoundaryCheckKind::ValidUnionTag { valid_tags } => {
            h.write_tag(5);
            h.write_u64(valid_tags.len() as u64);
            for &t in valid_tags {
                h.write_bytes(&t.to_le_bytes());
            }
        }
        BoundaryCheckKind::DlPackTensorBoundary {
            require_read_only,
            aligned,
        } => {
            h.write_tag(6);
            h.write_bool(*require_read_only);
            h.write_u32(*aligned);
        }
    }
}

/// Strictly iterative walk over by-value structs collecting nested UTF-8 string,
/// slice, and tagged-union boundary checks (`design/05-06 §9.2(2)`).
pub(super) fn collect_nested_struct_checks(
    arena: &CTypeArena,
    str_name: &str,
    param_index: u32,
    param_name: &str,
    root_tid: CTypeId,
    out: &mut Vec<BoundaryCheckStep>,
) {
    let mut stack: Vec<(CTypeId, Vec<String>)> = vec![(root_tid, Vec::new())];
    while let Some((tid, path)) = stack.pop() {
        match arena.get(tid) {
            Some(CType::Struct(def)) if def.name == str_name => {
                out.push(BoundaryCheckStep {
                    param_index,
                    param_name: param_name.to_owned(),
                    field_path: path,
                    kind: BoundaryCheckKind::Utf8AndTrailingNul,
                });
            }
            Some(CType::Struct(def)) if is_slice_struct(arena, &def.fields) => {
                out.push(BoundaryCheckStep {
                    param_index,
                    param_name: param_name.to_owned(),
                    field_path: path,
                    kind: BoundaryCheckKind::NonNullIfNonEmpty,
                });
            }
            Some(CType::Struct(def)) => {
                for field in def.fields.iter().rev() {
                    let mut next_path = path.clone();
                    next_path.push(field.name.clone());
                    stack.push((field.ty, next_path));
                }
            }
            Some(CType::TaggedUnion(tu)) => {
                let valid_tags = tu.variants.iter().map(|v| v.tag).collect();
                out.push(BoundaryCheckStep {
                    param_index,
                    param_name: param_name.to_owned(),
                    field_path: path,
                    kind: BoundaryCheckKind::ValidUnionTag { valid_tags },
                });
            }
            _ => {}
        }
    }
}

fn is_slice_struct(arena: &CTypeArena, fields: &[CFieldDef]) -> bool {
    if fields.len() != 2 {
        return false;
    }
    let has_len = fields
        .iter()
        .any(|f| f.name == "len" && matches!(arena.get(f.ty), Some(CType::Prim(CPrim::SizeT))));
    let has_ptr = fields.iter().any(|f| {
        (f.name == "items" || f.name == "ptr")
            && matches!(arena.get(f.ty), Some(CType::Pointer { .. }))
    });
    has_len && has_ptr
}
