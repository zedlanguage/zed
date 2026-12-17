//! Fail-closed identifier, signature, contract, and lifetime validation for
//! `@export("c")` and `@export("dlpack")` specifications (`design/05-06 §9`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;

use crate::c_abi::{CPrim, CType, CTypeArena};

use super::spec::{
    ExportFnSpec, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    FfiExportError, MAX_DLPACK_RANK,
};

pub(crate) const RESERVED_C_CPP_KEYWORDS: &[&str] = &[
    "_Alignas",
    "_Alignof",
    "_Atomic",
    "_Bool",
    "_Complex",
    "_Generic",
    "_Imaginary",
    "_Noreturn",
    "_Static_assert",
    "_Thread_local",
    "alignas",
    "alignof",
    "and",
    "and_eq",
    "asm",
    "auto",
    "bitand",
    "bitor",
    "bool",
    "break",
    "case",
    "catch",
    "char",
    "char16_t",
    "char32_t",
    "char8_t",
    "class",
    "co_await",
    "co_return",
    "co_yield",
    "compl",
    "concept",
    "const",
    "const_cast",
    "consteval",
    "constexpr",
    "constinit",
    "continue",
    "decltype",
    "default",
    "delete",
    "do",
    "double",
    "dynamic_cast",
    "else",
    "enum",
    "explicit",
    "export",
    "extern",
    "false",
    "float",
    "for",
    "friend",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "mutable",
    "namespace",
    "new",
    "noexcept",
    "not",
    "not_eq",
    "nullptr",
    "operator",
    "or",
    "or_eq",
    "private",
    "protected",
    "public",
    "register",
    "reinterpret_cast",
    "requires",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "static_assert",
    "static_cast",
    "struct",
    "switch",
    "template",
    "this",
    "thread_local",
    "throw",
    "true",
    "try",
    "typedef",
    "typeid",
    "typename",
    "union",
    "unsigned",
    "using",
    "virtual",
    "void",
    "volatile",
    "wchar_t",
    "while",
    "xor",
    "xor_eq",
];

/// Returns `true` iff `name` is a valid non-reserved ASCII C11/C++23 identifier.
#[must_use]
pub fn is_valid_c_ident(name: &str) -> bool {
    let bytes = name.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    if first == b'_'
        && bytes
            .get(1)
            .is_some_and(|&b| b == b'_' || b.is_ascii_uppercase())
    {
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
    for p in &f.params {
        if !p.has_default {
            continue;
        }
        let has_field = format!("has_{}", p.name);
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
    validate_failure_atoms(f)
}

fn validate_failure_atoms(f: &ExportFnSpec) -> Result<(), FfiExportError> {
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

#[cfg(test)]
mod tests {
    use super::{RESERVED_C_CPP_KEYWORDS, is_valid_c_ident};

    #[test]
    fn reserved_keyword_table_is_strictly_sorted() {
        for pair in RESERVED_C_CPP_KEYWORDS.windows(2) {
            assert!(
                pair[0] < pair[1],
                "keyword list out of order: {:?} >= {:?}",
                pair[0],
                pair[1]
            );
        }
        assert!(!is_valid_c_ident("delete"));
        assert!(!is_valid_c_ident("_Foo"));
        assert!(!is_valid_c_ident("__bar"));
    }
}
