//! Re-exports the canonical UAX #15 normalization and `::chars` view helpers
//! from [`crate::unicode_norm`] for backwards compatibility with `abi_str` callers.

#![forbid(unsafe_code)]

pub use crate::unicode_norm::{NormForm, canonical_combining_class, normalize_str, str_chars};
