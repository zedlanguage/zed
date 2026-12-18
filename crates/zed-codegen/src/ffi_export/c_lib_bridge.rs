//! Generates the internal C11 bridge translation unit (`<prefix>__bridge.c`)
//! connecting `emit_c_wrappers` (`<prefix>__impl_<fn>`) to Cranelift-emitted
//! `zed_entry_<fid>` wrappers via `zed_rt_export_invoke` (`R7-03a/dag-export`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_zir::{FuncId, ModuleRcPlan, OwnershipMode, ZirModule};

use crate::CodegenError;
use crate::c_abi::{CPrim, CType, CTypeArena, CTypeId, emit_c_declarator};
use crate::ffi_export::{ExportManifest, ExportParamContract, ExportReturnMode, ExportedFnPlan};

/// Emits `<prefix>__bridge.c` defining hidden `<prefix>__impl_<zed_name>`
/// marshaling functions invoking `zed_rt_export_invoke`.
pub(super) fn emit_c_bridge_source(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    arena: &CTypeArena,
    manifest: &ExportManifest,
    names: Option<&Interner>,
) -> Result<String, CodegenError> {
    let pfx = &manifest.prefix;
    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "/* Generated internal Zed C-library bridge ({pfx}) */");
    let _ = writeln!(out, "#include \"{pfx}.h\"");
    let _ = writeln!(out, "#include <stddef.h>");
    let _ = writeln!(out, "#include <stdint.h>");
    let _ = writeln!(out, "#include <string.h>");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "typedef struct {{ uint64_t tag; uint64_t payload; }} zed_word_t;"
    );
    let _ = writeln!(
        out,
        "typedef struct {{ uint64_t kind; uint64_t a; uint64_t b; }} zed_export_arg_t;"
    );
    let _ = writeln!(
        out,
        "typedef zed_word_t (*zed_entry_fn_t)(void *ctx, const zed_word_t *args, size_t len);"
    );
    let _ = writeln!(
        out,
        concat!(
            "extern uint32_t zed_rt_export_invoke(zed_entry_fn_t entry, ",
            "const zed_export_arg_t *args, size_t len, uint64_t owned_mask, ",
            "uint8_t arena_mode, zed_word_t *out_word, ",
            "void **out_arena_ptr, size_t *out_arena_len);"
        )
    );
    let _ = writeln!(out);

    let mut by_export: FastHashMap<&str, FuncId> =
        FastHashMap::with_capacity_and_hasher(module.c_exports.len(), Default::default());
    for exp in &module.c_exports {
        by_export.entry(exp.zed_name.as_str()).or_insert(exp.func);
    }
    let mut by_sym: FastHashMap<SymId, FuncId> =
        FastHashMap::with_capacity_and_hasher(module.funcs.len(), Default::default());
    if names.is_some() {
        for (fid, f) in module.funcs.iter_enumerated() {
            by_sym.entry(f.name).or_insert(fid);
        }
    }
    for plan in &manifest.functions {
        let fid = by_export
            .get(plan.spec.zed_name.as_str())
            .copied()
            .or_else(|| {
                let want = names?.get(&plan.spec.zed_name)?;
                by_sym.get(&want).copied()
            });
        let Some(fid) = fid else {
            return Err(CodegenError::Backend(format!(
                "exported function `{}` missing from ZIR module",
                plan.spec.zed_name
            )));
        };
        emit_single_bridge_fn(&mut out, fid, rc_plan, arena, manifest, plan, names)?;
    }
    Ok(out)
}

pub(super) fn find_export_func_id(
    module: &ZirModule,
    zed_name: &str,
    names: Option<&Interner>,
) -> Option<FuncId> {
    if let Some(exp) = module.c_exports.iter().find(|e| e.zed_name == zed_name) {
        return Some(exp.func);
    }
    let interner = names?;
    let want = interner.get(zed_name)?;
    module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == want)
        .map(|(fid, _)| fid)
}

fn owned_param_mask(rc_plan: &ModuleRcPlan, fid: FuncId) -> u64 {
    let mut mask = 0u64;
    for (idx, &mode) in rc_plan.func_params(fid).iter().enumerate() {
        if idx < 64 && mode == OwnershipMode::Owned {
            mask |= 1u64 << idx;
        }
    }
    mask
}

fn format_bridge_params(
    arena: &CTypeArena,
    manifest: &ExportManifest,
    plan: &ExportedFnPlan,
) -> String {
    let mut decls = String::new();
    let mut first = true;
    for p in &plan.spec.params {
        if p.has_default {
            continue;
        }
        if !first {
            decls.push_str(", ");
        }
        first = false;
        decls.push_str(&emit_c_declarator(
            arena,
            p.c_ty,
            &p.name,
            manifest.standard,
        ));
    }
    if let Some(opts_name) = &plan.opts_struct_name {
        if !first {
            decls.push_str(", ");
        }
        let _ = write!(decls, "const struct {opts_name} *opts");
    }
    if decls.is_empty() {
        decls.push_str("void");
    }
    decls
}

fn emit_single_bridge_fn(
    out: &mut String,
    fid: FuncId,
    rc_plan: &ModuleRcPlan,
    arena: &CTypeArena,
    manifest: &ExportManifest,
    plan: &ExportedFnPlan,
    names: Option<&Interner>,
) -> Result<(), CodegenError> {
    let pfx = &manifest.prefix;
    let sym = &plan.spec.c_symbol;
    let res_ty = &plan.result_struct_name;
    let impl_sym = format!("{pfx}__impl_{}", plan.spec.c_symbol);
    let entry_sym = format!("zed_entry_{}", fid.0);
    let param_decls = format_bridge_params(arena, manifest, plan);
    let owned_mask = owned_param_mask(rc_plan, fid);
    let arena_flag: u8 = u8::from(plan.needs_arena_return);

    let _ = writeln!(
        out,
        "extern zed_word_t {entry_sym}(void *ctx, const zed_word_t *args, size_t len);"
    );
    let _ = writeln!(
        out,
        "__attribute__((visibility(\"hidden\"))) struct {res_ty} {impl_sym}({param_decls}) {{"
    );
    let _ = writeln!(out, "    struct {res_ty} res;");
    let _ = writeln!(out, "    memset(&res, 0, sizeof(res));");
    if plan.opts_struct_name.is_some() {
        let _ = writeln!(out, "    (void)opts;");
    }

    let req_params: Vec<_> = plan.spec.params.iter().filter(|p| !p.has_default).collect();
    if req_params.is_empty() {
        let _ = writeln!(out, "    const zed_export_arg_t *zed_args = NULL;");
    } else {
        let _ = writeln!(out, "    zed_export_arg_t zed_args[{}];", req_params.len());
        for (idx, p) in req_params.iter().enumerate() {
            emit_marshal_param(out, arena, idx, &p.name, p.c_ty, &p.contract)?;
        }
    }

    let _ = writeln!(out, "    zed_word_t zed_ret = {{0ULL, 0ULL}};");
    let _ = writeln!(out, "    void *zed_arena_ptr = NULL;");
    let _ = writeln!(out, "    size_t zed_arena_len = 0U;");
    let _ = writeln!(
        out,
        "    uint32_t zed_rc = zed_rt_export_invoke({entry_sym}, zed_args, {}U, \
            {owned_mask}ULL, {arena_flag}U, &zed_ret, &zed_arena_ptr, &zed_arena_len);",
        req_params.len()
    );
    let _ = writeln!(out, "    if (zed_rc != 0U) {{");
    let _ = writeln!(out, "        res.tag = {sym}_result_invalidArgument;");
    let _ = writeln!(out, "        return res;");
    let _ = writeln!(out, "    }}");
    emit_bridge_return_handling(out, arena, plan, names)?;
    let _ = writeln!(out, "    return res;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    Ok(())
}

fn emit_bridge_return_handling(
    out: &mut String,
    arena: &CTypeArena,
    plan: &ExportedFnPlan,
    names: Option<&Interner>,
) -> Result<(), CodegenError> {
    let sym = &plan.spec.c_symbol;
    if !plan.spec.failure_atoms.is_empty() {
        let _ = writeln!(out, "    if (zed_ret.tag == 5ULL) {{");
        for atom in &plan.spec.failure_atoms {
            if let Some(sym_id) = names.and_then(|i| i.get(atom)) {
                let _ = writeln!(
                    out,
                    "        if (zed_ret.payload == {}ULL) {{ res.tag = {sym}_result_{atom}; return res; }}",
                    sym_id.0
                );
            }
        }
        let _ = writeln!(out, "        res.tag = {sym}_result_invalidArgument;");
        let _ = writeln!(out, "        return res;");
        let _ = writeln!(out, "    }}");
    }
    let _ = writeln!(out, "    res.tag = {sym}_result_ok;");
    match &plan.spec.ret_mode {
        ExportReturnMode::ContiguousDagArena => {
            let _ = writeln!(out, "    res.arena_root = zed_arena_ptr;");
            let _ = writeln!(out, "    res.arena_bytes = zed_arena_len;");
        }
        ExportReturnMode::DirectValue => emit_unmarshal_return(out, arena, plan.spec.ret_c_ty)?,
        ExportReturnMode::DlPackReadOnlyTensor { .. } => {
            let _ = writeln!(out, "    (void)zed_arena_ptr; (void)zed_arena_len;");
        }
    }
    Ok(())
}

fn emit_marshal_param(
    out: &mut String,
    arena: &CTypeArena,
    idx: usize,
    name: &str,
    tid: CTypeId,
    contract: &ExportParamContract,
) -> Result<(), CodegenError> {
    if matches!(contract, ExportParamContract::LentUtf8String) {
        let _ = writeln!(out, "    zed_args[{idx}].kind = 1ULL;");
        let _ = writeln!(
            out,
            "    zed_args[{idx}].a = (uint64_t)(uintptr_t){name}.ptr;"
        );
        let _ = writeln!(out, "    zed_args[{idx}].b = (uint64_t){name}.len;");
        return Ok(());
    }
    match arena.get(tid) {
        Some(CType::Prim(CPrim::Bool)) => {
            let _ = writeln!(out, "    zed_args[{idx}].kind = 0ULL;");
            let _ = writeln!(out, "    zed_args[{idx}].a = 1ULL;");
            let _ = writeln!(out, "    zed_args[{idx}].b = {name} ? 1ULL : 0ULL;");
        }
        Some(CType::Prim(CPrim::F32)) => {
            let _ = writeln!(
                out,
                "    {{ double zed_d = (double){name}; uint64_t zed_b = 0ULL; \
                memcpy(&zed_b, &zed_d, 8U); zed_args[{idx}].kind = 0ULL; \
                zed_args[{idx}].a = 3ULL; zed_args[{idx}].b = zed_b; }}"
            );
        }
        Some(CType::Prim(CPrim::F64)) => {
            let _ = writeln!(
                out,
                "    {{ uint64_t zed_b = 0ULL; memcpy(&zed_b, &{name}, 8U); \
                zed_args[{idx}].kind = 0ULL; zed_args[{idx}].a = 3ULL; \
                zed_args[{idx}].b = zed_b; }}"
            );
        }
        Some(CType::Prim(p)) if p.is_signed_int() => {
            let _ = writeln!(out, "    zed_args[{idx}].kind = 0ULL;");
            let _ = writeln!(out, "    zed_args[{idx}].a = 2ULL;");
            let _ = writeln!(out, "    zed_args[{idx}].b = (uint64_t)(int64_t){name};");
        }
        Some(CType::Prim(p)) if p.is_integer() => {
            let _ = writeln!(out, "    zed_args[{idx}].kind = 0ULL;");
            let _ = writeln!(out, "    zed_args[{idx}].a = 2ULL;");
            let _ = writeln!(out, "    zed_args[{idx}].b = (uint64_t){name};");
        }
        Some(CType::Pointer { .. }) => {
            let _ = writeln!(out, "    zed_args[{idx}].kind = 0ULL;");
            let _ = writeln!(out, "    zed_args[{idx}].a = 2ULL;");
            let _ = writeln!(out, "    zed_args[{idx}].b = (uint64_t)(uintptr_t){name};");
        }
        other => {
            return Err(CodegenError::Backend(format!(
                "unsupported C-library bridge parameter `{name}` type: {other:?}"
            )));
        }
    }
    Ok(())
}

fn emit_unmarshal_return(
    out: &mut String,
    arena: &CTypeArena,
    tid: CTypeId,
) -> Result<(), CodegenError> {
    match arena.get(tid) {
        Some(CType::Prim(CPrim::Void)) => Ok(()),
        Some(CType::Prim(CPrim::Bool)) => {
            let _ = writeln!(out, "    res.value = (zed_ret.payload != 0ULL);");
            Ok(())
        }
        Some(CType::Prim(CPrim::F32)) => {
            let _ = writeln!(
                out,
                concat!(
                    "    {{ double zed_d = 0.0; memcpy(&zed_d, &zed_ret.payload, 8U); ",
                    "res.value = (float)zed_d; }}"
                )
            );
            Ok(())
        }
        Some(CType::Prim(CPrim::F64)) => {
            let _ = writeln!(out, "    memcpy(&res.value, &zed_ret.payload, 8U);");
            Ok(())
        }
        Some(CType::Prim(p)) if p.is_signed_int() => {
            let _ = writeln!(
                out,
                "    res.value = ({})(int64_t)zed_ret.payload;",
                p.c_name()
            );
            Ok(())
        }
        Some(CType::Prim(p)) if p.is_integer() => {
            let _ = writeln!(out, "    res.value = ({})zed_ret.payload;", p.c_name());
            Ok(())
        }
        Some(CType::Pointer { .. }) => {
            let _ = writeln!(out, "    res.value = (void *)(uintptr_t)zed_ret.payload;");
            Ok(())
        }
        other => Err(CodegenError::Backend(format!(
            "unsupported C-library bridge direct return type: {other:?}"
        ))),
    }
}
