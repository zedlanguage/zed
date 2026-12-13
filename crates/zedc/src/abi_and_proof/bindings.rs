//! Deterministic C11 (`--lang c`) and Python `ctypes` (`--lang python`) ABI
//! bindings generators for `zedc abi bindings <FILE> [--lang c|python]`.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use anyhow::{Context, Result, bail};
use zed_codegen::c_abi::{CPrim, CType, CTypeArena, CTypeId, LayoutCache, emit_c_declarator};
use zed_codegen::ffi_export::{ExportManifest, ExportParamContract, ExportedFnPlan, emit_c_header};

/// Target language supported by `zedc abi bindings`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BindingsLang {
    /// ISO C11 header with `static_assert` layout checks and typed inline wrappers.
    C,
    /// Zero-dependency Python 3 `ctypes` typed wrapper module matching `--c-library`.
    Python,
}

impl BindingsLang {
    /// Parses a CLI `--lang` string (`c`, `c11`, `python`, `py`).
    pub(crate) fn parse(raw: &str) -> Result<Self> {
        match raw.to_ascii_lowercase().as_str() {
            "c" | "c11" => Ok(Self::C),
            "python" | "py" => Ok(Self::Python),
            other => bail!("unsupported `--lang` `{other}`; expected `c` or `python`"),
        }
    }
}

/// Public helper used by PMU scaling benchmarks to time `zedc abi bindings`
/// end-to-end (`build_export_spec` -> `plan_c_exports` -> `emit_bindings`) in-process.
#[doc(hidden)]
pub fn bench_emit_abi_bindings(source: &str, prefix: &str, lang: &str) -> Result<String> {
    let target_lang = BindingsLang::parse(lang)?;
    let mut interner = zed_intern::Interner::new();
    let parsed = zed_syntax::parse_module_with_mode(
        zed_span::FileId(0),
        source,
        &mut interner,
        zed_driver::SyntaxMode::DotAssign,
    );
    if !parsed.errors.is_empty() {
        bail!("parse failed ({} error(s))", parsed.errors.len());
    }
    let mut arena = CTypeArena::new();
    let spec = super::build_export_spec(
        &mut arena,
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        prefix,
    )?;
    let (cache, manifest) =
        zed_codegen::ffi_export::plan_c_exports(&arena, &spec).context("C ABI planning failed")?;
    emit_bindings(target_lang, &arena, &cache, &manifest)
}

/// Emits C11 or Python `ctypes` bindings for `manifest`.
pub(crate) fn emit_bindings(
    lang: BindingsLang,
    arena: &CTypeArena,
    cache: &LayoutCache,
    manifest: &ExportManifest,
) -> Result<String> {
    match lang {
        BindingsLang::C => emit_c_bindings(arena, cache, manifest),
        BindingsLang::Python => Ok(emit_python_bindings(arena, manifest)),
    }
}

fn emit_c_bindings(
    arena: &CTypeArena,
    cache: &LayoutCache,
    manifest: &ExportManifest,
) -> Result<String> {
    let base = emit_c_header(arena, cache, manifest).context("C header emission failed")?;
    let pfx = &manifest.prefix;
    let upper = pfx.to_ascii_uppercase();
    let mut out = String::with_capacity(base.len() + 1024);
    let guard = format!("#endif /* {upper}_H */");
    let body = base.trim_end().strip_suffix(&guard).unwrap_or(&base);
    out.push_str(body);
    let _ = writeln!(
        out,
        "\n/* === Zed C11 Typed Wrappers & static_assert Checks === */"
    );
    let _ = writeln!(out, "#if !defined(__cplusplus)");
    let _ = writeln!(out, "#include <assert.h>");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "#include <string.h>");
    let _ = writeln!(
        out,
        "static_assert(sizeof(struct {pfx}_str) == 2 * sizeof(size_t), \"{pfx}_str size\");"
    );
    for entry in &manifest.type_plan.ordered_types {
        if matches!(arena.get(entry.tid), Some(CType::Struct(_))) {
            let _ = writeln!(
                out,
                "static_assert(sizeof(struct {}) == {}, \"struct {} size\");",
                entry.canonical_name, entry.size, entry.canonical_name
            );
        }
    }
    let _ = writeln!(
        out,
        "static inline bool {pfx}_check_abi(void) {{ return strcmp({pfx}_abi_hash(), {upper}_ABI_HASH) == 0; }}"
    );
    for f in &manifest.functions {
        emit_c_typed_wrapper(&mut out, arena, manifest, f);
    }
    let _ = writeln!(out, "{guard}");
    Ok(out)
}

fn emit_c_typed_wrapper(
    out: &mut String,
    arena: &CTypeArena,
    manifest: &ExportManifest,
    f: &ExportedFnPlan,
) {
    let c_sym = &f.spec.c_symbol;
    let mut params = Vec::with_capacity(f.spec.params.len());
    let mut call_args = Vec::with_capacity(f.spec.params.len());
    for p in &f.spec.params {
        if matches!(p.contract, ExportParamContract::LentUtf8String) {
            params.push(format!("struct {}_str {}", manifest.prefix, p.name));
        } else {
            params.push(emit_c_declarator(arena, p.c_ty, &p.name, manifest.standard));
        }
        call_args.push(p.name.clone());
    }
    let p_list = if params.is_empty() {
        "void".to_owned()
    } else {
        params.join(", ")
    };
    let a_list = call_args.join(", ");
    let _ = writeln!(
        out,
        "static inline struct {} {c_sym}_call({p_list}) {{ return {c_sym}({a_list}); }}",
        f.result_struct_name
    );
    let _ = writeln!(
        out,
        "static inline bool {c_sym}_is_ok(struct {} r) {{ return r.tag == {}_ok; }}",
        f.result_struct_name, f.result_struct_name
    );
}

fn emit_python_bindings(arena: &CTypeArena, manifest: &ExportManifest) -> String {
    let pfx = &manifest.prefix;
    let cls = pascal_case(pfx);
    let mut out = String::with_capacity(2048 + manifest.functions.len() * 320);
    let _ = writeln!(
        out,
        "\"\"\"Generated typed ctypes bindings for Zed C library `{pfx}`.\"\"\""
    );
    let _ = writeln!(out, "from __future__ import annotations");
    let _ = writeln!(out, "import ctypes");
    let _ = writeln!(out, "from pathlib import Path");
    let _ = writeln!(out);
    let _ = writeln!(out, "ABI_PREFIX: str = \"{pfx}\"");
    let _ = writeln!(out, "ABI_VERSION: str = \"{}\"", manifest.version);
    let _ = writeln!(out, "ABI_HASH: str = \"{}\"", manifest.abi_hash.to_hex());
    let _ = writeln!(out);
    let _ = writeln!(out, "class ZedAbiError(RuntimeError):");
    let _ = writeln!(
        out,
        "    \"\"\"Raised on ABI hash drift or failure-atom return from `{pfx}`.\"\"\""
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "class ZedStr(ctypes.Structure):");
    let _ = writeln!(
        out,
        "    _fields_ = [(\"len\", ctypes.c_size_t), (\"ptr\", ctypes.c_char_p)]"
    );
    let _ = writeln!(out);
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
        let rcls = pascal_case(&f.result_struct_name);
        let is_void = !f.needs_arena_return
            && matches!(arena.get(f.spec.ret_c_ty), Some(CType::Prim(CPrim::Void)));
        let ok_ct = if f.needs_arena_return {
            "ctypes.c_void_p".to_owned()
        } else {
            ctype_to_ctypes(arena, f.spec.ret_c_ty, manifest)
        };
        let _ = writeln!(out, "class {rcls}(ctypes.Structure):");
        let _ = writeln!(out, "    TAG_OK = 0");
        let _ = writeln!(out, "    TAG_INVALID_ARGUMENT = 1");
        for (i, atom) in f.spec.failure_atoms.iter().enumerate() {
            let _ = writeln!(out, "    TAG_{} = {}", atom.to_ascii_uppercase(), i + 2);
        }
        if is_void {
            let _ = writeln!(
                out,
                "    _fields_ = [(\"tag\", ctypes.c_uint32), (\"invalid_param_index\", ctypes.c_uint32)]\n"
            );
        } else {
            let _ = writeln!(
                out,
                "    _fields_ = [(\"tag\", ctypes.c_uint32), (\"invalid_param_index\", ctypes.c_uint32), (\"value\", {ok_ct})]\n"
            );
        }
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
        let argtypes: Vec<String> = f
            .spec
            .params
            .iter()
            .map(|p| {
                if matches!(p.contract, ExportParamContract::LentUtf8String) {
                    "ZedStr".to_owned()
                } else {
                    ctype_to_ctypes(arena, p.c_ty, manifest)
                }
            })
            .collect();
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

fn emit_python_method(
    out: &mut String,
    arena: &CTypeArena,
    manifest: &ExportManifest,
    f: &ExportedFnPlan,
) {
    let mname = &f.spec.zed_name;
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
            format!("{}: {py_ty}", p.name)
        })
        .collect();
    let ret_hint = if f.needs_arena_return {
        "int".to_owned()
    } else {
        ctype_to_py_hint(arena, f.spec.ret_c_ty, manifest)
    };
    let _ = writeln!(
        out,
        "    def {mname}(self, {}) -> {ret_hint}:",
        sig_params.join(", ")
    );
    let mut call_args = Vec::with_capacity(f.spec.params.len());
    for p in &f.spec.params {
        if matches!(p.contract, ExportParamContract::LentUtf8String) {
            let _ = writeln!(out, "        _b_{0} = {0}.encode(\"utf-8\")", p.name);
            call_args.push(format!("ZedStr(len(_b_{0}), _b_{0})", p.name));
        } else {
            call_args.push(p.name.clone());
        }
    }
    let is_void = !f.needs_arena_return
        && matches!(arena.get(f.spec.ret_c_ty), Some(CType::Prim(CPrim::Void)));
    let _ = writeln!(
        out,
        "        res = self._lib.{csym}({})",
        call_args.join(", ")
    );
    let _ = writeln!(out, "        if res.tag != 0:");
    let _ = writeln!(
        out,
        "            raise ZedAbiError(f\"{mname} failed with atom tag {{res.tag}} (param={{res.invalid_param_index}})\")"
    );
    if is_void {
        let _ = writeln!(out, "        return None");
    } else {
        let _ = writeln!(out, "        return res.value");
    }
    let _ = writeln!(out);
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
