//! Safe binary `ZFFI` descriptor decoder and library candidate path resolver
//! shared by direct and isolated `@foreign` runtime dispatch (`R7-03a/foreign-call`).

#![forbid(unsafe_code)]

/// Post-condition return refinement decoded from a `ZFFI` wire descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecodedFfiRetRefinement {
    /// Optional inclusive lower bound on returned integer values.
    pub min: Option<i64>,
    /// Optional inclusive upper bound on returned integer values.
    pub max: Option<i64>,
    /// `true` when returned pointers/handles/integers must be non-null / non-zero.
    pub non_empty: bool,
    /// Interned failure-atom `SymId` emitted on boundary refinement violation.
    pub fail_atom: u32,
}

/// Decoded binary FFI call descriptor emitted into `.rodata` by `zed-codegen`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedFfiDesc {
    /// `true` when `@foreign(..., isolate: true)`.
    pub isolated: bool,
    /// `true` when return registers a linear `mustConsume` handle.
    pub ret_must_consume: bool,
    /// Return `ZirFfiPrim` wire tag (`0..=17`).
    pub ret_prim: u8,
    /// Interned `#lost` atom ID (`u32::MAX` if absent).
    pub lost_atom: u32,
    /// Interned `#signal` atom ID (`u32::MAX` if absent).
    pub signal_atom: u32,
    /// Interned `#exit` atom ID (`u32::MAX` if absent).
    pub exit_atom: u32,
    /// Interned `#none` atom ID (`u32::MAX` if absent).
    pub none_atom: u32,
    /// Parameter wire tags (`0..=17`).
    pub param_prims: Vec<u8>,
    /// Per-parameter `with consumes()` linear consumption flags.
    pub param_consumes: Vec<bool>,
    /// Target native library name or path.
    pub library: String,
    /// Target native C symbol name.
    pub symbol: String,
    /// Optional C release/abort finalizer symbol name.
    pub release_symbol: Option<String>,
    /// Optional post-condition return refinement checked at the FFI return wrapper.
    pub ret_refinement: Option<DecodedFfiRetRefinement>,
}

/// Parses a binary `ZFFI` call descriptor emitted by `zed-codegen`.
#[must_use]
pub fn decode_ffi_desc(bytes: &[u8]) -> Option<DecodedFfiDesc> {
    if bytes.len() < 24 || &bytes[0..4] != b"ZFFI" {
        return None;
    }
    let flags = bytes[4];
    let ret_prim = bytes[5];
    let arity = usize::from(bytes[6]);
    let lost_atom = u32::from_le_bytes(bytes[8..12].try_into().ok()?);
    let signal_atom = u32::from_le_bytes(bytes[12..16].try_into().ok()?);
    let exit_atom = u32::from_le_bytes(bytes[16..20].try_into().ok()?);
    let none_atom = u32::from_le_bytes(bytes[20..24].try_into().ok()?);
    let mut pos = 24usize;
    if bytes.len() < pos + arity * 2 {
        return None;
    }
    let param_prims = bytes[pos..pos + arity].to_vec();
    pos += arity;
    let param_consumes = bytes[pos..pos + arity].iter().map(|&b| b != 0).collect();
    pos += arity;
    let library = read_u16_str(bytes, &mut pos)?;
    let symbol = read_u16_str(bytes, &mut pos)?;
    let rel = read_u16_str(bytes, &mut pos)?;
    let ret_refinement = if (flags & 8) != 0 {
        Some(decode_ret_refinement(bytes, &mut pos)?)
    } else {
        None
    };
    Some(DecodedFfiDesc {
        isolated: (flags & 1) != 0,
        ret_must_consume: (flags & 2) != 0,
        ret_prim,
        lost_atom,
        signal_atom,
        exit_atom,
        none_atom,
        param_prims,
        param_consumes,
        library,
        symbol,
        release_symbol: (!rel.is_empty()).then_some(rel),
        ret_refinement,
    })
}

fn decode_ret_refinement(bytes: &[u8], pos: &mut usize) -> Option<DecodedFfiRetRefinement> {
    if bytes.len() < *pos + 21 {
        return None;
    }
    let rflags = bytes[*pos];
    let min_raw = i64::from_le_bytes(bytes[*pos + 1..*pos + 9].try_into().ok()?);
    let max_raw = i64::from_le_bytes(bytes[*pos + 9..*pos + 17].try_into().ok()?);
    let fail_atom = u32::from_le_bytes(bytes[*pos + 17..*pos + 21].try_into().ok()?);
    *pos += 21;
    Some(DecodedFfiRetRefinement {
        min: ((rflags & 1) != 0).then_some(min_raw),
        max: ((rflags & 2) != 0).then_some(max_raw),
        non_empty: (rflags & 4) != 0,
        fail_atom,
    })
}

/// Checks raw foreign return bits against any post-condition refinement on `desc`.
/// Returns `Some(fail_atom)` when untrusted foreign code violates the boundary
/// contract, preventing out-of-domain values from entering proven Zed code.
#[must_use]
pub fn check_ffi_ret_refinement(desc: &DecodedFfiDesc, bits: u64) -> Option<u32> {
    let rr = desc.ret_refinement?;
    let fail = if rr.fail_atom != u32::MAX {
        rr.fail_atom
    } else if desc.lost_atom != u32::MAX {
        desc.lost_atom
    } else {
        crate::word::builtin_atom::TYPE_MISMATCH
    };
    match desc.ret_prim {
        2..=11 => {
            let val: i128 = match desc.ret_prim {
                2 => i128::from(bits as i8),
                3 => i128::from(bits as u8),
                4 => i128::from(bits as i16),
                5 => i128::from(bits as u16),
                6 => i128::from(bits as i32),
                7 => i128::from(bits as u32),
                8 | 10 => i128::from(bits as i64),
                _ => i128::from(bits),
            };
            if rr.min.is_some_and(|lo| val < i128::from(lo))
                || rr.max.is_some_and(|hi| val > i128::from(hi))
                || (rr.non_empty && val == 0)
            {
                return Some(fail);
            }
            None
        }
        14..=17 if rr.non_empty && bits == 0 => Some(fail),
        _ => None,
    }
}

fn read_u16_str(bytes: &[u8], pos: &mut usize) -> Option<String> {
    if bytes.len() < *pos + 2 {
        return None;
    }
    let len = usize::from(u16::from_le_bytes([bytes[*pos], bytes[*pos + 1]]));
    *pos += 2;
    if bytes.len() < *pos + len {
        return None;
    }
    let s = std::str::from_utf8(&bytes[*pos..*pos + len])
        .ok()?
        .to_owned();
    *pos += len;
    Some(s)
}

/// Returns `true` when `library` is either a bare library name/soname (free of `/`, `\`,
/// `:`, control characters, and `.`/`..`) or a normalized absolute POSIX path free of
/// empty, `.`, or `..` components.
#[must_use]
pub fn is_valid_foreign_library_spec(library: &str) -> bool {
    if library.is_empty()
        || library == "."
        || library == ".."
        || library.bytes().any(|b| b < 0x20 || b == 0x7f || b == b'\\')
    {
        return false;
    }
    if library.contains('/') {
        return library.starts_with('/')
            && !library.ends_with('/')
            && library[1..]
                .split('/')
                .all(|seg| !seg.is_empty() && seg != "." && seg != "..");
    }
    !library.contains(':')
}

fn normalize_valid_ffi_search_dir(raw: &str) -> Option<&str> {
    let dir = raw.strip_suffix('/').unwrap_or(raw);
    if dir.is_empty()
        || !dir.starts_with('/')
        || dir.bytes().any(|b| b < 0x20 || b == 0x7f || b == b'\\')
    {
        return None;
    }
    dir[1..]
        .split('/')
        .all(|seg| !seg.is_empty() && seg != "." && seg != "..")
        .then_some(dir)
}

/// Resolves candidate shared-library file paths for a logical `@foreign` library token.
#[must_use]
pub fn candidate_library_paths(library: &str) -> Vec<String> {
    let extra = std::env::var("ZED_FFI_LIB_PATH").ok();
    candidate_library_paths_with(library, extra.as_deref())
}

/// Resolves candidate shared-library file paths using an optional colon-delimited search path.
#[doc(hidden)]
#[must_use]
pub fn candidate_library_paths_with(library: &str, extra_dirs: Option<&str>) -> Vec<String> {
    if !is_valid_foreign_library_spec(library) {
        return Vec::new();
    }
    if library.starts_with('/') {
        return vec![library.to_owned()];
    }
    let mut out = Vec::new();
    match library {
        "c" | "libc" => out.push("libc.so.6".to_owned()),
        "m" | "libm" => out.push("libm.so.6".to_owned()),
        other => {
            let mut names = vec![other.to_owned()];
            if !other.ends_with(".so") && !other.contains(".so.") {
                if !other.starts_with("lib") {
                    names.push(format!("lib{other}.so"));
                }
                names.push(format!("{other}.so"));
            }
            if let Some(extra) = extra_dirs {
                for dir in extra.split(':').filter_map(normalize_valid_ffi_search_dir) {
                    for n in &names {
                        out.push(format!("{dir}/{n}"));
                    }
                }
            }
            out.extend(names);
        }
    }
    out
}

/// Derives a safe path-free identifier token for `IsolateConfig::library`.
#[must_use]
pub(crate) fn logical_library_token(library: &str) -> String {
    let base = std::path::Path::new(library)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(library);
    let mut tok = String::with_capacity(base.len());
    for ch in base.chars() {
        if ch.is_ascii_alphanumeric() || matches!(ch, '_' | '-' | '.' | '+') {
            tok.push(ch);
        } else {
            tok.push('_');
        }
    }
    if tok.is_empty() || tok == "." || tok.contains("..") {
        "foreign_lib".to_owned()
    } else {
        tok
    }
}
