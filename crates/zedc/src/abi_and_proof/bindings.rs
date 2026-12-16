//! Deterministic C11 (`--lang c`) and Python `ctypes` (`--lang python`) ABI
//! bindings generators for `zedc abi bindings <FILE> [--lang c|python]`.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use anyhow::{Context, Result, bail};
use zed_codegen::c_abi::{CType, CTypeArena, LayoutCache, emit_c_declarator};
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

fn validate_manifest_for_codegen(arena: &CTypeArena, manifest: &ExportManifest) -> Result<()> {
    use super::c_spec::validate_abi_ident;
    validate_abi_ident("manifest prefix", &manifest.prefix)?;
    if !manifest
        .version
        .bytes()
        .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Z' | b'.' | b'-' | b'+' | b'_'))
    {
        bail!(
            "invalid manifest version `{}` for codegen",
            manifest.version
        );
    }
    for entry in &manifest.type_plan.ordered_types {
        validate_abi_ident("exported type", &entry.canonical_name)?;
        match arena.get(entry.tid) {
            Some(CType::Struct(sd)) => {
                for f in &sd.fields {
                    validate_abi_ident("struct field", &f.name)?;
                }
            }
            Some(CType::Enum(ed)) => {
                for v in &ed.variants {
                    validate_abi_ident("enum variant", &v.name)?;
                }
            }
            _ => {}
        }
    }
    for f in &manifest.functions {
        validate_abi_ident("exported C symbol", &f.spec.c_symbol)?;
        validate_abi_ident("exported function", &f.spec.zed_name)?;
        for p in &f.spec.params {
            validate_abi_ident("exported parameter", &p.name)?;
        }
        for atom in &f.spec.failure_atoms {
            validate_abi_ident("failure atom", atom)?;
        }
    }
    Ok(())
}

/// Emits C11 or Python `ctypes` bindings for `manifest`.
pub(crate) fn emit_bindings(
    lang: BindingsLang,
    arena: &CTypeArena,
    cache: &LayoutCache,
    manifest: &ExportManifest,
) -> Result<String> {
    validate_manifest_for_codegen(arena, manifest)?;
    match lang {
        BindingsLang::C => emit_c_bindings(arena, cache, manifest),
        BindingsLang::Python => Ok(super::bindings_py::emit_python_bindings(arena, manifest)),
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
    let _ = writeln!(
        out,
        "#if !defined(__cplusplus)\n#include <assert.h>\n#endif\n#include <string.h>"
    );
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
    let mut params = Vec::with_capacity(f.spec.params.len() + 1);
    let mut call_args = Vec::with_capacity(f.spec.params.len() + 1);
    for p in f.spec.params.iter().filter(|p| !p.has_default) {
        if matches!(p.contract, ExportParamContract::LentUtf8String) {
            params.push(format!("struct {}_str {}", manifest.prefix, p.name));
        } else {
            params.push(emit_c_declarator(arena, p.c_ty, &p.name, manifest.standard));
        }
        call_args.push(p.name.clone());
    }
    if let Some(opts_name) = &f.opts_struct_name {
        params.push(format!("const struct {opts_name} *opts"));
        call_args.push("opts".to_owned());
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
