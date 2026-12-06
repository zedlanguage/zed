//! Fail-closed identifier, signature, contract, and lifetime validation for
//! `@export("c")` and `@export("dlpack")` specifications (`design/05-06 §9`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;

use crate::c_abi::{CPrim, CType, CTypeArena};

use super::spec::{
    ExportFnSpec, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    FfiExportError, MAX_DLPACK_RANK,
};

const RESERVED_C_CPP_KEYWORDS: &[&str] = &[
    "alignas",
    "alignof",
    "auto",
    "bool",
    "break",
    "case",
    "char",
    "class",
    "const",
    "continue",
    "default",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "false",
    "float",
    "for",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "namespace",
    "new",
    "nullptr",
    "operator",
    "private",
    "protected",
    "public",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "template",
    "this",
    "true",
    "typedef",
    "typename",
    "union",
    "unsigned",
    "virtual",
    "void",
    "volatile",
    "while",
];

/// Returns `true` iff `name` is a valid non-reserved ASCII C11/C++11 identifier.
#[must_use]
pub fn is_valid_c_ident(name: &str) -> bool {
    let bytes = name.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    if !bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    RESERVED_C_CPP_KEYWORDS.binary_search(&name).is_err()
}

pub(crate) fn validate_module_spec(
    arena: &CTypeArena,
    spec: &ExportModuleSpec,
) -> Result<(), FfiExportError> {
    if !is_valid_c_ident(&spec.prefix) {
        return Err(FfiExportError::InvalidIdentifier {
            role: "prefix",
            name: spec.prefix.clone(),
        });
    }
    if spec.version.is_empty()
        || spec
            .version
            .bytes()
            .any(|b| b < 0x20 || b == b'"' || b == b'\\' || b > 0x7E)
    {
        return Err(FfiExportError::InvalidVersion(spec.version.clone()));
    }
    let mut seen_symbols: FastHashSet<&str> = FastHashSet::default();
    for f in &spec.functions {
        if !is_valid_c_ident(&f.c_symbol) {
            return Err(FfiExportError::InvalidIdentifier {
                role: "c_symbol",
                name: f.c_symbol.clone(),
            });
        }
        if !seen_symbols.insert(f.c_symbol.as_str()) {
            return Err(FfiExportError::DuplicateExportSymbol(f.c_symbol.clone()));
        }
        validate_fn_spec(arena, f)?;
    }
    Ok(())
}

fn validate_fn_spec(arena: &CTypeArena, f: &ExportFnSpec) -> Result<(), FfiExportError> {
    if f.zed_name.is_empty() || f.zed_name.bytes().any(|b| b < 0x20 || b == 0x7F) {
        return Err(FfiExportError::InvalidIdentifier {
            role: "zed_name",
            name: f.zed_name.clone(),
        });
    }
    let mut param_names: FastHashSet<&str> = FastHashSet::default();
    let mut default_names: FastHashSet<&str> = FastHashSet::default();
    for p in &f.params {
        if !is_valid_c_ident(&p.name) {
            return Err(FfiExportError::InvalidIdentifier {
                role: "param",
                name: p.name.clone(),
            });
        }
        if !param_names.insert(p.name.as_str()) {
            return Err(FfiExportError::DuplicateParamName {
                symbol: f.c_symbol.clone(),
                param: p.name.clone(),
            });
        }
        if p.has_default {
            default_names.insert(p.name.as_str());
        }
        match arena.get(p.c_ty) {
            Some(CType::Opaque { name }) => {
                return Err(FfiExportError::OpaqueByValue {
                    symbol: f.c_symbol.clone(),
                    name: name.clone(),
                });
            }
            Some(CType::Prim(CPrim::Void)) => {
                return Err(FfiExportError::InvalidParamType {
                    symbol: f.c_symbol.clone(),
                    param: p.name.clone(),
                    reason: "void parameter is forbidden in C ABI",
                });
            }
            _ => {}
        }
    }
    for &dname in &default_names {
        let has_field = format!("has_{dname}");
        if default_names.contains(has_field.as_str()) {
            return Err(FfiExportError::DuplicateParamName {
                symbol: f.c_symbol.clone(),
                param: has_field,
            });
        }
    }
    if let Some(CType::Opaque { name }) = arena.get(f.ret_c_ty) {
        return Err(FfiExportError::OpaqueByValue {
            symbol: f.c_symbol.clone(),
            name: name.clone(),
        });
    }
    for p in &f.params {
        validate_param_contract(f, p, &param_names)?;
    }
    validate_return_mode(f, &param_names)?;
    let mut seen_atoms: FastHashSet<&str> = FastHashSet::default();
    for atom in &f.failure_atoms {
        if !is_valid_c_ident(atom) || atom == "ok" || atom == "invalidArgument" {
            return Err(FfiExportError::InvalidIdentifier {
                role: "failure_atom",
                name: atom.clone(),
            });
        }
        if !seen_atoms.insert(atom.as_str()) {
            return Err(FfiExportError::DuplicateFailureAtom {
                symbol: f.c_symbol.clone(),
                atom: atom.clone(),
            });
        }
    }
    Ok(())
}

fn validate_param_contract(
    f: &ExportFnSpec,
    p: &ExportParam,
    param_names: &FastHashSet<&str>,
) -> Result<(), FfiExportError> {
    match &p.contract {
        ExportParamContract::LentTaggedUnion { valid_tags } => {
            if valid_tags.is_empty() {
                return Err(FfiExportError::InvalidUnionContract {
                    symbol: f.c_symbol.clone(),
                    param: p.name.clone(),
                    reason: "valid_tags must be non-empty",
                });
            }
            let mut uniq: FastHashSet<i128> = FastHashSet::default();
            for &t in valid_tags {
                if !uniq.insert(t) {
                    return Err(FfiExportError::InvalidUnionContract {
                        symbol: f.c_symbol.clone(),
                        param: p.name.clone(),
                        reason: "duplicate discriminant tag",
                    });
                }
            }
        }
        ExportParamContract::HeldTensorInput {
            held_by, aligned, ..
        } => {
            if *aligned == 0 || !aligned.is_power_of_two() {
                return Err(FfiExportError::InvalidAlignment {
                    symbol: f.c_symbol.clone(),
                    align: *aligned,
                });
            }
            if let Some(holder) = held_by
                && (holder == &p.name || !param_names.contains(holder.as_str()))
            {
                return Err(FfiExportError::UnknownHeldByHolder {
                    symbol: f.c_symbol.clone(),
                    holder: holder.clone(),
                });
            }
        }
        _ => {}
    }
    Ok(())
}

fn validate_return_mode(
    f: &ExportFnSpec,
    param_names: &FastHashSet<&str>,
) -> Result<(), FfiExportError> {
    if f.kind == super::spec::ExportKind::DlPack
        && !matches!(f.ret_mode, ExportReturnMode::DlPackReadOnlyTensor { .. })
    {
        return Err(FfiExportError::InvalidDlPackSpec {
            symbol: f.c_symbol.clone(),
            reason: "dlpack export must return DlPackReadOnlyTensor",
        });
    }
    if let ExportReturnMode::DlPackReadOnlyTensor {
        dtype,
        rank,
        read_only,
        held_by_param,
        ..
    } = &f.ret_mode
    {
        if !*read_only {
            return Err(FfiExportError::DlPackMustBeReadOnly {
                symbol: f.c_symbol.clone(),
            });
        }
        if *rank > MAX_DLPACK_RANK {
            return Err(FfiExportError::InvalidDlPackSpec {
                symbol: f.c_symbol.clone(),
                reason: "tensor rank exceeds MAX_DLPACK_RANK",
            });
        }
        if dtype.item_bytes().is_err() {
            return Err(FfiExportError::InvalidDlPackSpec {
                symbol: f.c_symbol.clone(),
                reason: "invalid DLDataType bits or lanes",
            });
        }
        if let Some(holder) = held_by_param
            && !param_names.contains(holder.as_str())
        {
            return Err(FfiExportError::UnknownHeldByHolder {
                symbol: f.c_symbol.clone(),
                holder: holder.clone(),
            });
        }
    }
    Ok(())
}
