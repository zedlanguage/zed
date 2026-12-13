//! On-demand prelude type resolution for the full fixed-width / sub-byte
//! integer (`i1`..`i128`, `u1`..`u128`, `t1_58`) and extended GPU/CPU float
//! (`f128`, `tf32`, `f8e4m3*`, `f8e5m2*`, `bf8`, `f6*`, `f4e2m1`, `e8m0`) family.

#![forbid(unsafe_code)]

use zed_intern::{StringInterner, SymId};
use zed_span::Span;

use crate::model::{DefId, DefInfo, DefKind, ScopeId, UnitId, Visibility};
use crate::scopes::{LexicalEnv, TyEntry};

/// Returns `true` iff `name` is a built-in extended numeric type (`i1`..`i128`,
/// `u1`..`u128`, `t1_58`, or extended GPU/CPU float formats).
#[must_use]
pub fn is_builtin_numeric_type_name(name: &str) -> bool {
    if matches!(
        name,
        "t1_58"
            | "f128"
            | "tf32"
            | "f8e4m3"
            | "f8e4m3fn"
            | "f8e4m3fnuz"
            | "f8e5m2"
            | "bf8"
            | "f8e5m2fnuz"
            | "f6e2m3"
            | "f6e3m2"
            | "f4e2m1"
            | "e8m0"
    ) {
        return true;
    }
    let digits = if let Some(r) = name.strip_prefix('i') {
        r
    } else if let Some(r) = name.strip_prefix('u') {
        r
    } else {
        return false;
    };
    if digits.is_empty() || digits.starts_with('0') || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    digits.parse::<u8>().is_ok_and(|n| (1..=128).contains(&n))
}

/// Looks up `sym` in `env` or lazily registers a built-in numeric type (`i1..i128`,
/// `u1..u128`, `t1_58`, extended GPU/CPU floats) when unshadowed.
pub(crate) fn lookup_or_builtin_type(
    env: &mut LexicalEnv,
    interner: &StringInterner,
    sym: SymId,
) -> Result<Option<DefId>, Vec<DefId>> {
    match env.lookup_type_checked(sym) {
        Ok(Some(def)) => Ok(Some(def)),
        Ok(None) => Ok(try_resolve_builtin_numeric_type(env, interner, sym)),
        Err(cands) => Err(cands),
    }
}

fn try_resolve_builtin_numeric_type(
    env: &mut LexicalEnv,
    interner: &StringInterner,
    sym: SymId,
) -> Option<DefId> {
    let name = interner.resolve(sym)?;
    if !is_builtin_numeric_type_name(name) {
        return None;
    }
    let def_id = env.defs.push(DefInfo {
        name: sym,
        kind: DefKind::Prelude { is_func: false },
        visibility: Visibility::Public,
        unit: UnitId(0),
        scope: ScopeId(0),
        span: Span::synthetic(),
        is_top: true,
    });
    let stack = env.ty_stacks.get_or_insert_with(sym.0, Vec::new);
    stack.push(TyEntry {
        scope: ScopeId(0),
        def: def_id,
        ambiguous_defs: Vec::new(),
    });
    env.visible_ty_syms.insert(sym);
    Some(def_id)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recognizes_full_numeric_type_spectrum_and_rejects_invalid_widths() {
        for ok in [
            "i1",
            "u1",
            "t1_58",
            "i4",
            "u4",
            "i7",
            "u7",
            "i12",
            "u24",
            "i128",
            "u128",
            "f128",
            "tf32",
            "f8e4m3",
            "f8e4m3fn",
            "f8e4m3fnuz",
            "f8e5m2",
            "bf8",
            "f8e5m2fnuz",
            "f6e2m3",
            "f6e3m2",
            "f4e2m1",
            "e8m0",
        ] {
            assert!(is_builtin_numeric_type_name(ok), "{ok}");
        }
        for bad in [
            "i0", "u0", "i129", "u129", "i08", "i", "u", "f256", "posit8",
        ] {
            assert!(!is_builtin_numeric_type_name(bad), "{bad}");
        }
    }
}
