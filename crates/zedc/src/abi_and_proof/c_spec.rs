//! Strict target- and standard-aware AST -> [`ExportModuleSpec`] lowering shared
//! by `zedc abi dump` and `zedc build --c-library` (`R7-03a/c-layout`,
//! `R7-03a/dag-export`, `design/05-06 §§2, 9`).

#![forbid(unsafe_code)]

use anyhow::{Result, bail};
use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CPrim, CTypeArena, CTypeId};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
};
use zed_hash::{FastHashSet, FxHashMap};
use zed_intern::Interner;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, Type as AstType, TypeId as AstTypeId};

use super::c_spec_types::{
    LowerSpecCtx, extract_bool_named, extract_fixed_array_len, extract_str_arg, extract_str_named,
    lower_all_structs_topo, lower_surface_to_c_checked, unwrap_decl_annots,
};

/// Returns the compile-host [`CAbiTarget`].
#[must_use]
pub(crate) const fn host_c_abi_target() -> CAbiTarget {
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    {
        CAbiTarget::Win64
    }
    #[cfg(all(target_os = "windows", target_arch = "aarch64"))]
    {
        CAbiTarget::Aarch64Windows
    }
    #[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
    {
        CAbiTarget::Aarch64Apple
    }
    #[cfg(all(
        not(target_os = "windows"),
        not(target_vendor = "apple"),
        target_arch = "aarch64"
    ))]
    {
        CAbiTarget::Aarch64Aapcs64
    }
    #[cfg(target_arch = "wasm32")]
    {
        CAbiTarget::Wasm32
    }
    #[cfg(not(any(
        all(target_os = "windows", target_arch = "x86_64"),
        target_arch = "aarch64",
        target_arch = "wasm32"
    )))]
    {
        CAbiTarget::SysVAmd64
    }
}

/// Parses a CLI `--target-abi` selector into [`CAbiTarget`].
pub(crate) fn parse_target_abi(raw: &str) -> Result<CAbiTarget> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "sysv-amd64" | "sysv" | "x86_64" => Ok(CAbiTarget::SysVAmd64),
        "aarch64-aapcs64" | "aarch64" | "arm64" => Ok(CAbiTarget::Aarch64Aapcs64),
        "aarch64-apple" | "apple-arm64" | "macos-arm64" => Ok(CAbiTarget::Aarch64Apple),
        "aarch64-windows" | "windows-arm64" | "win-arm64" => Ok(CAbiTarget::Aarch64Windows),
        "win64" | "msvc" => Ok(CAbiTarget::Win64),
        "wasm32" | "wasm" => Ok(CAbiTarget::Wasm32),
        "rv32im" | "riscv32" => Ok(CAbiTarget::Rv32Im),
        "cortex-m" | "cortexm" => Ok(CAbiTarget::CortexM),
        other => bail!(
            "unsupported `--target-abi` `{other}`; expected one of: sysv-amd64, aarch64-aapcs64, \
             aarch64-apple, aarch64-windows, win64, wasm32, rv32im, cortex-m"
        ),
    }
}

/// Parses a CLI `--std` selector into [`AbiStandard`].
pub(crate) fn parse_abi_standard(raw: &str) -> Result<AbiStandard> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "c11" => Ok(AbiStandard::C11),
        "cpp11" | "c++11" => Ok(AbiStandard::Cpp11),
        other => bail!("unsupported `--std` `{other}`; expected `c11` or `cpp11`"),
    }
}

/// Validates that `raw` is a safe ASCII C11/Python identifier (`[A-Za-z_][A-Za-z0-9_]*`, `<= 128` bytes).
pub(super) fn validate_abi_ident(kind: &str, raw: &str) -> Result<()> {
    const MAX_ABI_IDENT_LEN: usize = 128;
    let bytes = raw.as_bytes();
    if bytes.is_empty() || bytes.len() > MAX_ABI_IDENT_LEN {
        bail!("invalid {kind} identifier `{raw}`: length must be 1..={MAX_ABI_IDENT_LEN}");
    }
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        || !bytes[1..]
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        bail!("invalid {kind} identifier `{raw}`: expected ASCII [A-Za-z_][A-Za-z0-9_]*");
    }
    Ok(())
}

/// Strictly lowers parsed AST structs and exported functions into an
/// [`ExportModuleSpec`], failing closed on any unknown or non-C-ABI type.
#[expect(
    clippy::too_many_arguments,
    reason = "export spec builder takes arena, AST, decls, interner, prefix, target, std, filter"
)]
pub(crate) fn build_export_spec_checked(
    arena: &mut CTypeArena,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    prefix: &str,
    target: CAbiTarget,
    standard: AbiStandard,
    only_annotated_exports: bool,
) -> Result<ExportModuleSpec> {
    validate_abi_ident("--prefix", prefix)?;
    let mut ctx = LowerSpecCtx {
        arena,
        ast,
        interner,
        prefix,
        structs: FxHashMap::default(),
        str_struct_tid: None,
    };
    let exported_types = lower_all_structs_topo(&mut ctx, top_decls)?;
    let has_explicit_export = top_decls
        .iter()
        .any(|&raw| find_c_export_annot(ast, raw, interner).is_some());
    let filter_annotated = only_annotated_exports || has_explicit_export;

    let mut functions = Vec::new();
    for &raw in top_decls {
        let export_annot = find_c_export_annot(ast, raw, interner);
        if filter_annotated && export_annot.is_none() {
            continue;
        }
        if let Some(spec) = build_exported_fn_spec_checked(&mut ctx, raw, export_annot.as_ref())? {
            functions.push(spec);
        }
    }
    if only_annotated_exports && functions.is_empty() {
        bail!("no `@export(\"c\")` functions found in module for `--c-library` build");
    }
    Ok(ExportModuleSpec {
        prefix: prefix.to_owned(),
        version: env!("CARGO_PKG_VERSION").to_owned(),
        target,
        standard,
        exported_types,
        functions,
    })
}

fn find_c_export_annot(ast: &AstArena, raw: DeclId, interner: &Interner) -> Option<Annot> {
    let (annots, _) = unwrap_decl_annots(ast, raw);
    annots.into_iter().find(|a| {
        interner.resolve(a.name) == Some("export")
            && matches!(
                extract_str_arg(ast, &a.args, 0, interner).as_deref(),
                Some("c" | "dlpack")
            )
    })
}

fn build_exported_fn_spec_checked(
    ctx: &mut LowerSpecCtx<'_>,
    raw_id: DeclId,
    export_annot: Option<&Annot>,
) -> Result<Option<ExportFnSpec>> {
    let (_, id) = unwrap_decl_annots(ctx.ast, raw_id);
    let Some(Decl::Function {
        name,
        params,
        ret_ty,
        local: false,
        ..
    }) = ctx.ast.decl(id)
    else {
        return Ok(None);
    };
    let fname = ctx.interner.resolve_or_empty(*name).to_owned();
    if fname == "main" || fname.starts_with("__") {
        return Ok(None);
    }
    let is_arena = export_annot
        .is_some_and(|a| extract_bool_named(ctx.ast, &a.args, "arena", ctx.interner) == Some(true));
    let custom_name =
        export_annot.and_then(|a| extract_str_named(ctx.ast, &a.args, "name", ctx.interner));
    let c_symbol = custom_name.unwrap_or_else(|| format!("{}_{fname}", ctx.prefix));
    validate_abi_ident("@export(\"c\", name = ...)", &c_symbol)?;

    let mut c_params = Vec::with_capacity(params.len());
    for p in params {
        let pname = ctx.interner.resolve_or_empty(p.name).to_owned();
        let Some(t) = p.ty else {
            bail!(
                "exported function `{fname}` parameter `{pname}` requires an explicit C ABI type"
            );
        };
        let is_utf8 = matches!(
            ctx.ast.ty(t),
            Some(AstType::Name(path))
                if path.last().and_then(|&s| ctx.interner.resolve(s)) == Some("Utf8String")
        );
        let pty = lower_surface_to_c_checked(ctx, t, is_arena)?;
        let mut ep = ExportParam::plain(pname, pty);
        if p.default.is_some() {
            ep = ep.with_default();
        }
        if is_utf8 {
            ep = ep.with_contract(ExportParamContract::LentUtf8String);
        }
        c_params.push(ep);
    }

    let (ret_c_ty, ret_mode, failure_atoms) = match ret_ty {
        Some(t) => lower_export_return(ctx, *t, is_arena, &fname)?,
        None => {
            if export_annot.is_some() {
                bail!("`@export(\"c\")` function `{fname}` requires an explicit return type");
            }
            (
                ctx.arena.prim(CPrim::Void),
                ExportReturnMode::DirectValue,
                Vec::new(),
            )
        }
    };

    Ok(Some(ExportFnSpec {
        c_symbol,
        zed_name: fname,
        kind: ExportKind::C,
        params: c_params,
        ret_c_ty,
        ret_mode,
        monomorph_args: Vec::new(),
        failure_atoms,
    }))
}

fn lower_export_return(
    ctx: &mut LowerSpecCtx<'_>,
    ret_tid: AstTypeId,
    is_arena: bool,
    fname: &str,
) -> Result<(CTypeId, ExportReturnMode, Vec<String>)> {
    if is_arena {
        let (mut atoms, mut seen_atoms) = (Vec::new(), FastHashSet::default());
        let mut payloads = Vec::new();
        let mut stack = vec![ret_tid];
        while let Some(tid) = stack.pop() {
            match ctx.ast.ty(tid) {
                Some(AstType::Or(arms)) => stack.extend(arms.iter().rev().copied()),
                Some(AstType::Atom(sym)) => {
                    let aname = ctx.interner.resolve_or_empty(*sym).to_owned();
                    validate_abi_ident("failure atom", &aname)?;
                    if seen_atoms.insert(aname.clone()) {
                        atoms.push(aname);
                    }
                }
                _ => payloads.push(tid),
            }
        }
        if payloads.len() > 1 {
            bail!("exported function `{fname}` returns an untagged multi-payload union");
        }
        if let Some(&payload) = payloads.first() {
            if is_arena_heap_return(ctx.ast, payload, ctx.interner) {
                return Ok((
                    ctx.arena.prim(CPrim::Void),
                    ExportReturnMode::ContiguousDagArena,
                    atoms,
                ));
            }
            let c_ty = lower_surface_to_c_checked(ctx, payload, false)?;
            return Ok((c_ty, ExportReturnMode::DirectValue, atoms));
        }
        return Ok((
            ctx.arena.prim(CPrim::I32),
            ExportReturnMode::DirectValue,
            atoms,
        ));
    }
    let c_ty = lower_surface_to_c_checked(ctx, ret_tid, false)?;
    Ok((c_ty, ExportReturnMode::DirectValue, Vec::new()))
}

fn is_arena_heap_return(ast: &AstArena, tid: AstTypeId, interner: &Interner) -> bool {
    match ast.ty(tid) {
        Some(AstType::Name(path)) => matches!(
            path.last().and_then(|&s| interner.resolve(s)),
            Some("Utf8String" | "Bytes")
        ),
        Some(AstType::Array(_)) => extract_fixed_array_len(ast, tid, interner).is_none(),
        Some(AstType::Apply { path, .. }) => matches!(
            path.last().and_then(|&s| interner.resolve(s)),
            Some("Set" | "Map")
        ),
        Some(AstType::Tuple(xs)) if !xs.is_empty() => true,
        Some(AstType::Record(_)) => true,
        _ => false,
    }
}

#[cfg(test)]
#[path = "c_spec_tests.rs"]
mod tests;
