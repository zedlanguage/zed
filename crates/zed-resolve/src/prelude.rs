//! Prelude configuration, canonical [`OverloadInterner`], and backwards-compatible
//! [`ScopeStack`].

use zed_hash::FastHashMap;
use zed_intern::{StringInterner, SymId};

use crate::model::{BindingId, ResolveError};
pub use crate::overload::{CandidateSlice, OverloadInterner};

/// Backwards-compatible lexical scope stack keyed by [`SymId`].
#[derive(Clone, Debug, Default)]
pub struct ScopeStack {
    frames: Vec<FastHashMap<SymId, BindingId>>,
    next_id: u32,
}

impl ScopeStack {
    /// Creates a stack with one root scope frame.
    #[must_use]
    pub fn new() -> Self {
        Self {
            frames: vec![FastHashMap::default()],
            next_id: 0,
        }
    }

    /// Enters a nested lexical scope.
    pub fn push_scope(&mut self) {
        self.frames.push(FastHashMap::default());
    }

    /// Exits the innermost lexical scope (preserving the root scope).
    pub fn pop_scope(&mut self) {
        if self.frames.len() > 1 {
            self.frames.pop();
        }
    }

    /// Binds `name` in the current innermost scope.
    pub fn define(&mut self, name: SymId) -> Result<BindingId, ResolveError> {
        let Some(top) = self.frames.last_mut() else {
            return Err(ResolveError::UnboundName(name));
        };
        if top.contains_key(&name) {
            return Err(ResolveError::DuplicateBinding(name));
        }
        let id = BindingId(self.next_id);
        self.next_id = self.next_id.saturating_add(1);
        top.insert(name, id);
        Ok(id)
    }

    /// Resolves `name` from innermost to outermost scope.
    #[must_use]
    pub fn lookup(&self, name: SymId) -> Option<BindingId> {
        for frame in self.frames.iter().rev() {
            if let Some(&id) = frame.get(&name) {
                return Some(id);
            }
        }
        None
    }
}

/// Standard built-in primitive types registered in the default Zed prelude.
pub const STANDARD_PRELUDE_TYPES: &[&str] = &[
    "int",
    "rat",
    "f16",
    "bf16",
    "f32",
    "f64",
    "bool",
    "Utf8String",
    "Bytes",
    "Unit",
    "Never",
    "Any",
    "u8",
    "u16",
    "u32",
    "u64",
    "i8",
    "i16",
    "i32",
    "i64",
    "Float",
    "Num",
    "IntervalSet",
    "MainArgs",
];

/// Standard overloadable prelude functions registered in the default Zed prelude.
pub const STANDARD_PRELUDE_FUNCS: &[&str] = &[
    "abs",
    "min",
    "max",
    "len",
    "map",
    "where",
    "foldl",
    "foldr",
    "round",
    "floor",
    "ceil",
    "trunc",
    "show",
    "print",
    "int",
    "f64",
    "f32",
    "Utf8String",
    "from_codepoint",
    "codec_apply",
    "str_from_bytes",
];

/// Sorted canonical list of public export names exposed by the embedded standard prelude.
///
/// Verified against the parsed embedded units by unit tests so this fast-path
/// lookup slice can never drift from `zed/prelude/*.zed`.
pub const EMBEDDED_PRELUDE_EXPORT_NAMES: &[&str] = &[
    "BadEncoding",
    "Banded",
    "BinWidth",
    "BoolOption",
    "CanonicalCodec",
    "Codec",
    "CodecClass",
    "CodecError",
    "CodecLayer",
    "CodecOpenRule",
    "Complex",
    "ComplexF64",
    "ComplexInt",
    "CsvQuote",
    "Diagonal",
    "Endian",
    "Hermitian",
    "IntOption",
    "IntResult",
    "InvalidMode",
    "InvertibilityTier",
    "LinalgError",
    "LossyCodec",
    "LowerTriangular",
    "NewlineMode",
    "Oct",
    "OctF64",
    "OctInt",
    "Ordering",
    "Orthogonal",
    "Pair",
    "ParseError",
    "Quat",
    "QuatF64",
    "QuatInt",
    "Spd",
    "StrOption",
    "StrResult",
    "Symmetric",
    "SyntaxError",
    "TsvMode",
    "Unitary",
    "UpperTriangular",
    "abs_diff",
    "alg_abs",
    "alg_add",
    "alg_div",
    "alg_eq",
    "alg_mul",
    "alg_neg",
    "alg_pow",
    "alg_scale",
    "alg_sub",
    "always",
    "and_then_option",
    "ascii_str",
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
    "bitreverse",
    "bool_not",
    "bswap",
    "byte_to_hex",
    "bytes_to_hex",
    "bzip2",
    "ceil_f64",
    "cexp",
    "checked_div",
    "cholesky",
    "clamp",
    "clog",
    "clz",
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
    "compare",
    "complex",
    "conj",
    "copysign",
    "cpow",
    "cross3",
    "cross7",
    "csqrt",
    "csv",
    "ctz",
    "cube",
    "dec_digit",
    "decode",
    "det",
    "div_or",
    "dot",
    "encode",
    "err_message",
    "escaped",
    "expm1",
    "fabs",
    "factorial",
    "flip_ordering",
    "floor_f64",
    "fma",
    "frobeniusNorm",
    "gcd",
    "gzip",
    "hex_nibble",
    "hex_nibble_upper",
    "hypot",
    "identity",
    "ilog",
    "ilog2",
    "im",
    "in_range",
    "int_to_dec",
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
    "inv",
    "invertibility_meet",
    "invertibility_rank",
    "iroot",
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
    "lcm",
    "lerp",
    "lines",
    "linesCrlf",
    "log1p",
    "map_option",
    "map_result",
    "matmul",
    "matvec",
    "max_ieee",
    "midpoint",
    "min_ieee",
    "mod_or",
    "norm2",
    "normSq",
    "oct",
    "oct8",
    "ordering_to_int",
    "outer",
    "popcount",
    "pow_int",
    "quat",
    "quat4",
    "rar",
    "rarArchive",
    "rarCompressed",
    "rawLines",
    "re",
    "result_or",
    "rotl",
    "rotr",
    "round_even",
    "sat_sub",
    "sign",
    "solve",
    "sqrt",
    "square",
    "swap_pair",
    "tar",
    "textDelimited",
    "textLines",
    "text_csv_needs_quote",
    "text_escape_needed",
    "text_is_strict_invalid",
    "text_newline_bytes",
    "text_tsv_forbidden_strict",
    "text_tsv_needs_escape",
    "then",
    "trace",
    "transpose",
    "trunc_f64",
    "tsv",
    "unwrap_or",
    "utf16Text",
    "utf16Units",
    "utf32Text",
    "utf8Text",
    "utf8TextReplace",
    "vfsList",
    "vfsRead",
    "via",
    "xz",
    "zipArchive",
];

/// Sorted canonical list of public non-struct type alias names exposed by the embedded prelude.
pub const EMBEDDED_PRELUDE_TYPE_NAMES: &[&str] = &[
    "BadEncoding",
    "BinWidth",
    "BoolOption",
    "CanonicalCodec",
    "Codec",
    "CodecClass",
    "CodecError",
    "CodecOpenRule",
    "Complex",
    "CsvQuote",
    "Endian",
    "IntOption",
    "IntResult",
    "InvalidMode",
    "InvertibilityTier",
    "LinalgError",
    "LossyCodec",
    "NewlineMode",
    "Oct",
    "Ordering",
    "ParseError",
    "Quat",
    "StrOption",
    "StrResult",
    "SyntaxError",
    "TsvMode",
];

/// Sorted canonical list of public struct names exposed by the embedded standard prelude.
pub const EMBEDDED_PRELUDE_STRUCT_NAMES: &[&str] = &[
    "Banded",
    "CodecLayer",
    "ComplexF64",
    "ComplexInt",
    "Diagonal",
    "Hermitian",
    "LowerTriangular",
    "OctF64",
    "OctInt",
    "Orthogonal",
    "Pair",
    "QuatF64",
    "QuatInt",
    "Spd",
    "Symmetric",
    "Unitary",
    "UpperTriangular",
];

/// Configuration specifying which prelude types and functions seed a [`crate::LexicalEnv`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PreludeConfig {
    /// Interned compiler built-in prelude type names.
    pub types: Vec<SymId>,
    /// Interned compiler built-in overloadable prelude function names.
    pub funcs: Vec<SymId>,
    /// Interned prelude-unit exported type names (Tier 4, shadowed by unit declarations).
    pub unit_types: Vec<SymId>,
    /// Interned prelude-unit exported struct names (Tier 4, type + ctor lookup after values).
    pub unit_structs: Vec<SymId>,
    /// Interned prelude-unit exported value/function names (Tier 4, shadowed by unit declarations).
    pub unit_values: Vec<SymId>,
}

impl PreludeConfig {
    /// Creates an empty prelude with no pre-populated definitions.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// Creates the standard Zed prelude by interning built-in type and function names.
    #[must_use]
    pub fn standard(interner: &mut StringInterner) -> Self {
        let types = STANDARD_PRELUDE_TYPES
            .iter()
            .map(|&name| interner.intern(name))
            .collect();
        let funcs = STANDARD_PRELUDE_FUNCS
            .iter()
            .map(|&name| interner.intern(name))
            .collect();
        Self {
            types,
            funcs,
            unit_types: Vec::new(),
            unit_structs: Vec::new(),
            unit_values: Vec::new(),
        }
    }

    /// Creates the standard prelude populated with all embedded `zed/prelude/*.zed`
    /// public exports directly from compile-time tables without reparsing or hashing.
    #[must_use]
    pub fn embedded_standard(interner: &mut StringInterner) -> Self {
        let mut cfg = Self::standard(interner);
        for &name in EMBEDDED_PRELUDE_TYPE_NAMES {
            cfg.add_unit_type(interner.intern(name));
        }
        for &name in EMBEDDED_PRELUDE_STRUCT_NAMES {
            cfg.add_unit_struct(interner.intern(name));
        }
        for &name in EMBEDDED_PRELUDE_EXPORT_NAMES {
            if EMBEDDED_PRELUDE_TYPE_NAMES.binary_search(&name).is_err()
                && EMBEDDED_PRELUDE_STRUCT_NAMES.binary_search(&name).is_err()
            {
                cfg.add_unit_value(interner.intern(name));
            }
        }
        cfg.unit_types.sort_unstable();
        cfg.unit_types.dedup();
        cfg.unit_structs.sort_unstable();
        cfg.unit_structs.dedup();
        cfg.unit_values.sort_unstable();
        cfg.unit_values.dedup();
        cfg
    }

    /// Adds a custom prelude type symbol.
    pub fn add_type(&mut self, name: SymId) {
        self.types.push(name);
    }

    /// Adds a custom overloadable prelude function symbol.
    pub fn add_func(&mut self, name: SymId) {
        self.funcs.push(name);
    }

    /// Adds a Tier-4 prelude-unit exported type symbol.
    pub fn add_unit_type(&mut self, name: SymId) {
        self.unit_types.push(name);
    }

    /// Adds a Tier-4 prelude-unit exported struct symbol.
    pub fn add_unit_struct(&mut self, name: SymId) {
        self.unit_structs.push(name);
    }

    /// Adds a Tier-4 prelude-unit exported value/function symbol.
    pub fn add_unit_value(&mut self, name: SymId) {
        self.unit_values.push(name);
    }
}
