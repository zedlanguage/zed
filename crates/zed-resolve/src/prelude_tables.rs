//! Static compile-time metadata tables for the embedded standard Zed prelude
//! (`R2-04` `prelude-load`).
//!
//! All tables are strictly sorted static slices verified against the parsed
//! `zed/prelude/*.zed` sources by integration tests, enabling `O(log N)`
//! zero-allocation classification and minimal unit-subset loading without
//! mutable global state.

use zed_syntax::ast::{AstArena, Decl, DeclId};

use crate::prelude::EMBEDDED_PRELUDE_EXPORT_NAMES;

/// Sorted canonical list of public embedded prelude functions that accept a
/// single receiver argument (`!params.is_empty() && params[1..].all(has_default)`)
/// and may therefore be invoked via zero-argument field UFCS (`recv.func`).
pub const EMBEDDED_PRELUDE_UNARY_FUNCS: &[&str] = &[
    "alg_abs",
    "alg_neg",
    "ascii_str",
    "bin_delimited",
    "bin_f32",
    "bin_f64",
    "bin_fixed_size",
    "bin_i16",
    "bin_i32",
    "bin_i64",
    "bin_is_big_endian",
    "bin_length_prefix_width",
    "bin_u16",
    "bin_u32",
    "bin_u64",
    "bin_uleb128_size",
    "bin_zigzag_decode",
    "bin_zigzag_encode",
    "bitreverse",
    "bool_not",
    "bswap",
    "byte_to_hex",
    "bytes_to_hex",
    "ceil_f64",
    "cexp",
    "cholesky",
    "clog",
    "clz",
    "codec_class_rank",
    "codec_class_tier",
    "codec_error_pos",
    "codec_is_canonical",
    "codec_is_lossless",
    "conj",
    "cos",
    "csqrt",
    "csv",
    "ctz",
    "cube",
    "dec_digit",
    "det",
    "exp",
    "expm1",
    "fabs",
    "factorial",
    "flip_ordering",
    "floor_f64",
    "frobeniusNorm",
    "hex_nibble",
    "hex_nibble_upper",
    "identity",
    "ilog2",
    "im",
    "int_to_dec",
    "interval_set_count",
    "interval_set_is_empty",
    "interval_set_len",
    "interval_set_singleton",
    "inv",
    "invertibility_rank",
    "is_eq",
    "is_err",
    "is_even",
    "is_gt",
    "is_lt",
    "is_none",
    "is_odd",
    "is_ok",
    "is_some",
    "isqrt",
    "log",
    "log1p",
    "norm2",
    "normSq",
    "ordering_to_int",
    "popcount",
    "re",
    "round_even",
    "sanitize",
    "sign",
    "sin",
    "sqrt",
    "square",
    "swap_pair",
    "tan",
    "textDelimited",
    "text_escape_needed",
    "text_is_strict_invalid",
    "text_newline_bytes",
    "text_tsv_forbidden_strict",
    "text_tsv_needs_escape",
    "trace",
    "transpose",
    "trunc_f64",
    "tsv",
    "vfsList",
];

const UNIT_0_CORE_EXPORTS: &[&str] = &[
    "BoolOption",
    "IntOption",
    "IntResult",
    "Ordering",
    "Pair",
    "StrOption",
    "StrResult",
    "always",
    "and_then_option",
    "bitreverse",
    "bool_not",
    "bswap",
    "checked_div",
    "clz",
    "compare",
    "ctz",
    "div_or",
    "err_message",
    "flip_ordering",
    "identity",
    "is_eq",
    "is_err",
    "is_gt",
    "is_lt",
    "is_none",
    "is_ok",
    "is_some",
    "map_option",
    "map_result",
    "mod_or",
    "ordering_to_int",
    "popcount",
    "result_or",
    "rotl",
    "rotr",
    "swap_pair",
    "unwrap_or",
];

const UNIT_1_MATH_EXPORTS: &[&str] = &[
    "abs_diff",
    "ceil_f64",
    "clamp",
    "copysign",
    "cube",
    "fabs",
    "factorial",
    "floor_f64",
    "fma",
    "gcd",
    "in_range",
    "is_even",
    "is_odd",
    "lcm",
    "lerp",
    "max_ieee",
    "midpoint",
    "min_ieee",
    "pow_int",
    "round_even",
    "sat_sub",
    "sign",
    "sqrt",
    "square",
    "trunc_f64",
];

const UNIT_2_CODEC_EXPORTS: &[&str] = &[
    "BadEncoding",
    "CanonicalCodec",
    "Codec",
    "CodecClass",
    "CodecError",
    "CodecLayer",
    "CodecOpenRule",
    "InvertibilityTier",
    "LossyCodec",
    "ParseError",
    "SyntaxError",
    "codec_bad_encoding",
    "codec_class_meet",
    "codec_class_rank",
    "codec_class_tier",
    "codec_compose_offset",
    "codec_error_pos",
    "codec_is_canonical",
    "codec_is_lossless",
    "codec_rebase_bad_encoding",
    "codec_then_layer",
    "decode",
    "encode",
    "invertibility_meet",
    "invertibility_rank",
    "then",
    "via",
];

const UNIT_3_CODEC_BIN_EXPORTS: &[&str] = &[
    "BinWidth",
    "Endian",
    "bin_base64",
    "bin_delimited",
    "bin_f32",
    "bin_f64",
    "bin_fixed_size",
    "bin_hex",
    "bin_i16",
    "bin_i32",
    "bin_i64",
    "bin_i8",
    "bin_is_big_endian",
    "bin_length_prefix_width",
    "bin_length_prefixed",
    "bin_sleb128",
    "bin_u16",
    "bin_u32",
    "bin_u64",
    "bin_u8",
    "bin_uleb128",
    "bin_uleb128_size",
    "bin_zigzag_decode",
    "bin_zigzag_encode",
    "bzip2",
    "gzip",
    "rar",
    "rarArchive",
    "rarCompressed",
    "tar",
    "vfsList",
    "vfsRead",
    "xz",
    "zipArchive",
];

const UNIT_4_CODEC_TEXT_EXPORTS: &[&str] = &[
    "CsvQuote",
    "InvalidMode",
    "NewlineMode",
    "TsvMode",
    "csv",
    "escaped",
    "lines",
    "linesCrlf",
    "rawLines",
    "textDelimited",
    "textLines",
    "text_csv_needs_quote",
    "text_escape_needed",
    "text_is_strict_invalid",
    "text_newline_bytes",
    "text_tsv_forbidden_strict",
    "text_tsv_needs_escape",
    "tsv",
    "utf16Text",
    "utf16Units",
    "utf32Text",
    "utf8Text",
    "utf8TextReplace",
];

const UNIT_5_ALGEBRAS_EXPORTS: &[&str] = &[
    "Complex",
    "ComplexF64",
    "ComplexInt",
    "Oct",
    "OctF64",
    "OctInt",
    "Quat",
    "QuatF64",
    "QuatInt",
    "alg_abs",
    "alg_add",
    "alg_div",
    "alg_eq",
    "alg_mul",
    "alg_neg",
    "alg_pow",
    "alg_scale",
    "alg_sub",
    "cexp",
    "clog",
    "complex",
    "conj",
    "cos",
    "cpow",
    "csqrt",
    "exp",
    "expm1",
    "hypot",
    "ilog",
    "ilog2",
    "im",
    "inv",
    "iroot",
    "isqrt",
    "log",
    "log1p",
    "normSq",
    "oct",
    "oct8",
    "quat",
    "quat4",
    "re",
    "sin",
    "tan",
];

const UNIT_6_LINALG_EXPORTS: &[&str] = &[
    "Banded",
    "Diagonal",
    "Hermitian",
    "LinalgError",
    "LowerTriangular",
    "Orthogonal",
    "Spd",
    "Symmetric",
    "Unitary",
    "UpperTriangular",
    "batched_matmul",
    "cholesky",
    "cross3",
    "cross7",
    "det",
    "dot",
    "frobeniusNorm",
    "inv",
    "matmul",
    "matvec",
    "norm2",
    "outer",
    "solve",
    "trace",
    "transpose",
];

const UNIT_7_INTERVAL_SET_EXPORTS: &[&str] = &[
    "interval_set_contains",
    "interval_set_count",
    "interval_set_diff",
    "interval_set_empty",
    "interval_set_from_range",
    "interval_set_intersect",
    "interval_set_is_disjoint",
    "interval_set_is_empty",
    "interval_set_is_subset",
    "interval_set_len",
    "interval_set_singleton",
    "interval_set_sym_diff",
    "interval_set_union",
];

const UNIT_8_TEXT_EXPORTS: &[&str] = &[
    "ascii_str",
    "byte_to_hex",
    "bytes_to_hex",
    "dec_digit",
    "hex_nibble",
    "hex_nibble_upper",
    "int_to_dec",
    "sanitize",
];

/// Sorted public export slices aligned 1-to-1 with [`crate::EMBEDDED_PRELUDE_UNITS`].
pub const EMBEDDED_PRELUDE_UNIT_EXPORTS: &[&[&str]] = &[
    UNIT_0_CORE_EXPORTS,
    UNIT_1_MATH_EXPORTS,
    UNIT_2_CODEC_EXPORTS,
    UNIT_3_CODEC_BIN_EXPORTS,
    UNIT_4_CODEC_TEXT_EXPORTS,
    UNIT_5_ALGEBRAS_EXPORTS,
    UNIT_6_LINALG_EXPORTS,
    UNIT_7_INTERVAL_SET_EXPORTS,
    UNIT_8_TEXT_EXPORTS,
];

/// Conservative transitive unit-index dependency bitmask for each unit in
/// [`crate::EMBEDDED_PRELUDE_UNITS`].
pub const EMBEDDED_PRELUDE_UNIT_DEP_MASKS: &[u16] = &[
    1 << 0,
    1 << 1,
    1 << 2,
    (1 << 2) | (1 << 3),
    (1 << 2) | (1 << 3) | (1 << 4),
    (1 << 1) | (1 << 5) | (1 << 6),
    (1 << 1) | (1 << 5) | (1 << 6),
    1 << 7,
    1 << 8,
];

/// Returns `true` when `name` is a public export of the embedded standard prelude.
#[must_use]
pub fn is_embedded_prelude_export(name: &str) -> bool {
    EMBEDDED_PRELUDE_EXPORT_NAMES.binary_search(&name).is_ok()
}

/// Returns `true` when `name` is a unary-callable public embedded prelude function
/// eligible for zero-argument field UFCS (`recv.name`).
#[must_use]
pub fn is_embedded_prelude_unary_func(name: &str) -> bool {
    EMBEDDED_PRELUDE_UNARY_FUNCS.binary_search(&name).is_ok()
}

/// Computes the conservative bitmask of [`crate::EMBEDDED_PRELUDE_UNITS`] needed
/// to provide all public export names yielded by `needed_exports`.
#[must_use]
pub fn embedded_prelude_unit_mask<'a>(needed_exports: impl IntoIterator<Item = &'a str>) -> u16 {
    let mut mask = 0u16;
    for name in needed_exports {
        for (idx, exports) in EMBEDDED_PRELUDE_UNIT_EXPORTS.iter().enumerate() {
            if exports.binary_search(&name).is_ok() {
                mask |= EMBEDDED_PRELUDE_UNIT_DEP_MASKS[idx];
            }
        }
    }
    mask
}

/// Returns `true` when `raw_id` (after unwrapping `@annot` wrappers) declares a
/// function or method callable via zero-argument field UFCS (`recv.name`):
/// `!params.is_empty() && params.iter().skip(1).all(|p| p.default.is_some())`.
#[must_use]
pub fn is_decl_unary_callable(arena: &AstArena, raw_id: DeclId) -> bool {
    let mut id = raw_id;
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
        id = *decl;
    }
    matches!(
        arena.decl(id),
        Some(Decl::Function { params, .. } | Decl::Method { params, .. })
            if !params.is_empty() && params.iter().skip(1).all(|p| p.default.is_some())
    )
}
