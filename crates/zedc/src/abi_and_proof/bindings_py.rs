//! Python 3 `ctypes` ABI bindings generator for `zedc abi bindings --lang python`.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_codegen::c_abi::{CPrim, CType, CTypeArena, CTypeId};
use zed_codegen::ffi_export::{
    ExportManifest, ExportParam, ExportParamContract, ExportReturnMode, ExportedFnPlan,
};

pub(super) fn emit_python_bindings(arena: &CTypeArena, manifest: &ExportManifest) -> String {
    let pfx = &manifest.prefix;
    let cls = pascal_case(pfx);
    let mut out = String::with_capacity(2048 + manifest.functions.len() * 320);
    let _ = writeln!(
        out,
        "\"\"\"Generated typed ctypes bindings for Zed C library `{pfx}`.\"\"\""
    );
    let _ = writeln!(
        out,
        "from __future__ import annotations\nimport ctypes\nfrom pathlib import Path\n"
    );
    let _ = writeln!(
        out,
        "ABI_PREFIX: str = \"{pfx}\"\nABI_VERSION: str = \"{}\"\nABI_HASH: str = \"{}\"\n",
        manifest.version,
        manifest.abi_hash.to_hex()
    );
    let _ = writeln!(
        out,
        "class ZedAbiError(RuntimeError):\n    \"\"\"Raised on ABI hash drift or failure-atom return from `{pfx}`.\"\"\"\n"
    );
    let _ = writeln!(
        out,
        "class ZedStr(ctypes.Structure):\n    _fields_ = [(\"len\", ctypes.c_size_t), (\"ptr\", ctypes.c_char_p)]\n"
    );
    emit_python_structs(&mut out, arena, manifest);
    emit_python_result_structs(&mut out, arena, manifest);
    emit_python_library_class(&mut out, arena, manifest, &cls);
    out
}

fn emit_python_structs(out: &mut String, arena: &CTypeArena, manifest: &ExportManifest) {
    for entry in &manifest.type_plan.ordered_types {
        match arena.get(entry.tid) {
            Some(CType::Struct(sd)) => {
                let py_cls = pascal_case(&entry.canonical_name);
                let _ = writeln!(out, "class {py_cls}(ctypes.Structure):");
                if let Some(pack) = sd.attr.pack {
                    let _ = writeln!(out, "    _pack_ = {pack}");
                }
                let _ = writeln!(out, "    _fields_ = [");
                for f in &sd.fields {
                    let ct = ctype_to_ctypes(arena, f.ty, manifest);
                    let _ = writeln!(out, "        (\"{}\", {ct}),", f.name);
                }
                let _ = writeln!(out, "    ]");
                let _ = writeln!(
                    out,
                    "assert ctypes.sizeof({py_cls}) == {}, \"ABI size drift on {py_cls}\"\n",
                    entry.size
                );
            }
            Some(CType::Enum(ed)) => {
                let py_cls = pascal_case(&entry.canonical_name);
                let _ = writeln!(out, "class {py_cls}:");
                for v in &ed.variants {
                    let _ = writeln!(out, "    {} = {}", v.name.to_ascii_uppercase(), v.value);
                }
                let _ = writeln!(out);
            }
            _ => {}
        }
    }
}

fn emit_python_result_structs(out: &mut String, arena: &CTypeArena, manifest: &ExportManifest) {
    for f in &manifest.functions {
        if let Some(opts_name) = &f.opts_struct_name {
            let ocls = pascal_case(opts_name);
            let _ = writeln!(out, "class {ocls}(ctypes.Structure):\n    _fields_ = [");
            for p in f.spec.params.iter().filter(|p| p.has_default) {
                let ct = if matches!(p.contract, ExportParamContract::LentUtf8String) {
                    "ZedStr".to_owned()
                } else {
                    ctype_to_ctypes(arena, p.c_ty, manifest)
                };
                let _ = writeln!(
                    out,
                    "        (\"has_{}\", ctypes.c_bool), (\"{}\", {ct}),",
                    p.name, p.name
                );
            }
            let _ = writeln!(out, "    ]\n");
        }
        let rcls = pascal_case(&f.result_struct_name);
        let _ = writeln!(
            out,
            "class {rcls}(ctypes.Structure):\n    TAG_OK = 0\n    TAG_INVALID_ARGUMENT = 1"
        );
        for (i, atom) in f.spec.failure_atoms.iter().enumerate() {
            let _ = writeln!(out, "    TAG_{} = {}", atom.to_ascii_uppercase(), i + 2);
        }
        let extra = match &f.spec.ret_mode {
            ExportReturnMode::ContiguousDagArena => {
                ", (\"arena_root\", ctypes.c_void_p), (\"arena_bytes\", ctypes.c_size_t)".to_owned()
            }
            ExportReturnMode::DlPackReadOnlyTensor { .. } => {
                ", (\"tensor\", ctypes.c_void_p)".to_owned()
            }
            ExportReturnMode::DirectValue
                if matches!(arena.get(f.spec.ret_c_ty), Some(CType::Prim(CPrim::Void))) =>
            {
                String::new()
            }
            ExportReturnMode::DirectValue => {
                format!(
                    ", (\"value\", {})",
                    ctype_to_ctypes(arena, f.spec.ret_c_ty, manifest)
                )
            }
        };
        let _ = writeln!(
            out,
            "    _fields_ = [(\"tag\", ctypes.c_uint32), (\"invalid_param_index\", ctypes.c_uint32){extra}]\n"
        );
    }
}

fn emit_python_library_class(
    out: &mut String,
    arena: &CTypeArena,
    manifest: &ExportManifest,
    cls: &str,
) {
    let pfx = &manifest.prefix;
    let _ = writeln!(out, "class {cls}Bindings:");
    let _ = writeln!(
        out,
        "    \"\"\"Typed ctypes wrapper for `{pfx}` shared library.\"\"\""
    );
    let _ = writeln!(out, "    def __init__(self, lib_path: str | Path) -> None:");
    let _ = writeln!(out, "        self._lib = ctypes.CDLL(str(lib_path))");
    let _ = writeln!(out, "        self._lib.{pfx}_abi_hash.argtypes = []");
    let _ = writeln!(
        out,
        "        self._lib.{pfx}_abi_hash.restype = ctypes.c_char_p"
    );
    let _ = writeln!(
        out,
        "        actual = self._lib.{pfx}_abi_hash().decode(\"utf-8\")"
    );
    let _ = writeln!(out, "        if actual != ABI_HASH:");
    let _ = writeln!(
        out,
        "            raise ZedAbiError(f\"ABI hash mismatch: expected {{ABI_HASH}}, got {{actual}}\")"
    );
    let _ = writeln!(
        out,
        "        self._lib.{pfx}_free.argtypes = [ctypes.c_void_p]"
    );
    let _ = writeln!(out, "        self._lib.{pfx}_free.restype = None");
    for f in &manifest.functions {
        let mut argtypes: Vec<String> = f
            .spec
            .params
            .iter()
            .filter(|p| !p.has_default)
            .map(|p| {
                if matches!(p.contract, ExportParamContract::LentUtf8String) {
                    "ZedStr".to_owned()
                } else {
                    ctype_to_ctypes(arena, p.c_ty, manifest)
                }
            })
            .collect();
        if let Some(opts_name) = &f.opts_struct_name {
            argtypes.push(format!("ctypes.POINTER({})", pascal_case(opts_name)));
        }
        let restype = pascal_case(&f.result_struct_name);
        let _ = writeln!(
            out,
            "        self._lib.{}.argtypes = [{}]",
            f.spec.c_symbol,
            argtypes.join(", ")
        );
        let _ = writeln!(
            out,
            "        self._lib.{}.restype = {restype}",
            f.spec.c_symbol
        );
    }
    let _ = writeln!(out);
    for f in &manifest.functions {
        emit_python_method(out, arena, manifest, f);
    }
    let _ = writeln!(
        out,
        "def load_library(lib_path: str | Path) -> {cls}Bindings:"
    );
    let _ = writeln!(out, "    return {cls}Bindings(lib_path)");
}

fn py_ident(raw: &str, escape_self: bool) -> String {
    const PY_KW: &[&str] = &[
        "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class",
        "continue", "def", "del", "elif", "else", "except", "finally", "for", "from", "global",
        "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return",
        "try", "while", "with", "yield",
    ];
    if (escape_self && raw == "self") || PY_KW.binary_search(&raw).is_ok() {
        format!("{raw}_")
    } else {
        raw.to_owned()
    }
}

fn emit_python_opts_args(
    out: &mut String,
    opts_name: &str,
    params: &[ExportParam],
    call_args: &mut Vec<String>,
) {
    let _ = writeln!(out, "        _opts = {}()", pascal_case(opts_name));
    for p in params.iter().filter(|p| p.has_default) {
        let pn = py_ident(&p.name, true);
        let _ = writeln!(
            out,
            "        if {pn} is not None:\n            _opts.has_{} = True",
            p.name
        );
        if matches!(p.contract, ExportParamContract::LentUtf8String) {
            let _ = writeln!(out, "            _b_{pn} = {pn}.encode(\"utf-8\")");
            let _ = writeln!(
                out,
                "            _opts.{} = ZedStr(len(_b_{pn}), _b_{pn})",
                p.name
            );
        } else {
            let _ = writeln!(out, "            _opts.{} = {pn}", p.name);
        }
    }
    call_args.push("ctypes.byref(_opts)".to_owned());
}

fn emit_python_method(
    out: &mut String,
    arena: &CTypeArena,
    manifest: &ExportManifest,
    f: &ExportedFnPlan,
) {
    let mname = py_ident(&f.spec.zed_name, false);
    let csym = &f.spec.c_symbol;
    let sig_params: Vec<String> = f
        .spec
        .params
        .iter()
        .map(|p| {
            let py_ty = if matches!(p.contract, ExportParamContract::LentUtf8String) {
                "str".to_owned()
            } else {
                ctype_to_py_hint(arena, p.c_ty, manifest)
            };
            let pn = py_ident(&p.name, true);
            if p.has_default {
                format!("{pn}: {py_ty} | None = None")
            } else {
                format!("{pn}: {py_ty}")
            }
        })
        .collect();
    let ret_hint = if f.needs_arena_return {
        "int".to_owned()
    } else {
        ctype_to_py_hint(arena, f.spec.ret_c_ty, manifest)
    };
    let sig_tail = if sig_params.is_empty() {
        String::new()
    } else {
        format!(", {}", sig_params.join(", "))
    };
    let _ = writeln!(out, "    def {mname}(self{sig_tail}) -> {ret_hint}:");
    let mut call_args = Vec::with_capacity(f.spec.params.len() + 1);
    for p in f.spec.params.iter().filter(|p| !p.has_default) {
        let pn = py_ident(&p.name, true);
        if matches!(p.contract, ExportParamContract::LentUtf8String) {
            let _ = writeln!(out, "        _b_{pn} = {pn}.encode(\"utf-8\")");
            call_args.push(format!("ZedStr(len(_b_{pn}), _b_{pn})"));
        } else {
            call_args.push(pn);
        }
    }
    if let Some(opts_name) = &f.opts_struct_name {
        emit_python_opts_args(out, opts_name, &f.spec.params, &mut call_args);
    }
    let _ = writeln!(
        out,
        "        res = self._lib.{csym}({})",
        call_args.join(", ")
    );
    let _ = writeln!(
        out,
        "        if res.tag != 0:\n            raise ZedAbiError(f\"{mname} failed with atom tag {{res.tag}} (param={{res.invalid_param_index}})\")"
    );
    let ret_expr = match &f.spec.ret_mode {
        ExportReturnMode::ContiguousDagArena => "res.arena_root",
        ExportReturnMode::DlPackReadOnlyTensor { .. } => "res.tensor",
        ExportReturnMode::DirectValue
            if matches!(arena.get(f.spec.ret_c_ty), Some(CType::Prim(CPrim::Void))) =>
        {
            "None"
        }
        ExportReturnMode::DirectValue => "res.value",
    };
    let _ = writeln!(out, "        return {ret_expr}\n");
}

fn ctype_to_ctypes(arena: &CTypeArena, tid: CTypeId, manifest: &ExportManifest) -> String {
    if let Some(name) = manifest.type_plan.name_by_tid.get(&tid)
        && matches!(arena.get(tid), Some(CType::Struct(_)))
    {
        return pascal_case(name);
    }
    match arena.get(tid) {
        Some(CType::Prim(p)) => cprim_to_ctypes(*p).to_owned(),
        Some(CType::Pointer { pointee, .. }) => {
            if matches!(
                arena.get(*pointee),
                Some(CType::Prim(CPrim::Void) | CType::Opaque { .. })
            ) {
                "ctypes.c_void_p".to_owned()
            } else {
                format!(
                    "ctypes.POINTER({})",
                    ctype_to_ctypes(arena, *pointee, manifest)
                )
            }
        }
        Some(CType::Array { elem, len }) => {
            format!("({} * {len})", ctype_to_ctypes(arena, *elem, manifest))
        }
        Some(CType::Enum(ed)) => cprim_to_ctypes(ed.repr).to_owned(),
        _ => "ctypes.c_void_p".to_owned(),
    }
}

const fn cprim_to_ctypes(p: CPrim) -> &'static str {
    match p {
        CPrim::Void => "None",
        CPrim::Bool => "ctypes.c_bool",
        CPrim::I8 => "ctypes.c_int8",
        CPrim::U8 => "ctypes.c_uint8",
        CPrim::I16 => "ctypes.c_int16",
        CPrim::U16 => "ctypes.c_uint16",
        CPrim::I32 => "ctypes.c_int32",
        CPrim::U32 => "ctypes.c_uint32",
        CPrim::I64 | CPrim::I128 => "ctypes.c_int64",
        CPrim::U64 | CPrim::U128 => "ctypes.c_uint64",
        CPrim::CLong => "ctypes.c_long",
        CPrim::CULong => "ctypes.c_ulong",
        CPrim::SizeT => "ctypes.c_size_t",
        CPrim::SSizeT | CPrim::PtrDiffT => "ctypes.c_ssize_t",
        CPrim::F32 => "ctypes.c_float",
        CPrim::F64 => "ctypes.c_double",
        CPrim::LongDouble => "ctypes.c_longdouble",
    }
}

fn ctype_to_py_hint(arena: &CTypeArena, tid: CTypeId, manifest: &ExportManifest) -> String {
    if let Some(name) = manifest.type_plan.name_by_tid.get(&tid)
        && matches!(arena.get(tid), Some(CType::Struct(_)))
    {
        return pascal_case(name);
    }
    match arena.get(tid) {
        Some(CType::Prim(CPrim::Void)) => "None".to_owned(),
        Some(CType::Prim(CPrim::Bool)) => "bool".to_owned(),
        Some(CType::Prim(CPrim::F32 | CPrim::F64 | CPrim::LongDouble)) => "float".to_owned(),
        Some(CType::Prim(_)) | Some(CType::Enum(_)) => "int".to_owned(),
        _ => "int".to_owned(),
    }
}

fn pascal_case(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut cap = true;
    for ch in raw.chars() {
        if ch == '_' || ch == '-' {
            cap = true;
        } else if cap {
            out.push(ch.to_ascii_uppercase());
            cap = false;
        } else {
            out.push(ch);
        }
    }
    if out.is_empty() {
        "ZedLib".to_owned()
    } else {
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CPrim, CTypeArena};
    use zed_codegen::ffi_export::{
        ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract,
        ExportReturnMode, plan_c_exports,
    };

    #[test]
    fn python_bindings_emit_opts_struct_and_default_params() {
        let mut arena = CTypeArena::new();
        let t_i64 = arena.prim(CPrim::I64);
        let t_void = arena.prim(CPrim::Void);
        let t_ptr_void = arena.ptr(t_void, true, true);
        let spec = ExportModuleSpec {
            prefix: "pycov".to_owned(),
            version: "0.1.0".to_owned(),
            target: CAbiTarget::SysVAmd64,
            standard: AbiStandard::C11,
            exported_types: vec![],
            functions: vec![ExportFnSpec {
                zed_name: "with_opts".to_owned(),
                c_symbol: "pycov_with_opts".to_owned(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam {
                        name: "req_s".to_owned(),
                        c_ty: t_ptr_void,
                        contract: ExportParamContract::LentUtf8String,
                        has_default: false,
                    },
                    ExportParam {
                        name: "opt_s".to_owned(),
                        c_ty: t_ptr_void,
                        contract: ExportParamContract::LentUtf8String,
                        has_default: true,
                    },
                    ExportParam {
                        name: "opt_n".to_owned(),
                        c_ty: t_i64,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: true,
                    },
                ],
                ret_c_ty: t_i64,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: vec!["bad_arg".to_owned()],
                monomorph_args: vec![],
            }],
        };
        let planned = plan_c_exports(&arena, &spec).ok();
        assert!(planned.is_some());
        if let Some((_layouts, manifest)) = planned {
            let py = emit_python_bindings(&arena, &manifest);
            assert!(py.contains("has_opt_s"));
            assert!(py.contains("has_opt_n"));
            assert!(py.contains("ZedStr"));
            assert!(py.contains("TAG_BAD_ARG"));
        }
    }
}
