//! Symmetric lent-argument boundary validators for exported C functions
//! (`design/05-06 §9.2`): validates NULL non-empty slices, UTF-8 + trailing NUL
//! strings, strictly ascending keys, and valid union discriminants returning
//! typed `InvalidArgReport { param_index, reason }` (`invalidArgument`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use thiserror::Error;

/// Exact boundary violation kind reported in `<fn>_result_invalidArgument`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InvalidArgReason {
    /// Non-empty slice/array/set/map passed a `NULL` data pointer (`len > 0 && ptr == NULL`).
    NullPointerWithNonZeroLen,
    /// Borrowed `zed_str` payload is not valid UTF-8.
    InvalidUtf8,
    /// Borrowed `zed_str` lacks its mandatory C trailing NUL terminator (`ptr[len] != '\0'`).
    MissingTrailingNul,
    /// Set or map keys are not strictly ascending (unsorted or duplicate).
    UnsortedOrDuplicateKeys,
    /// Tagged union discriminant does not match any declared variant tag.
    InvalidUnionTag,
}

/// Structured diagnostic returned on C entry boundary validation failure (`design/05-06 §9.2(2)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("invalidArgument at parameter {param_index}: {reason:?}")]
pub struct InvalidArgReport {
    /// Zero-based index of the first invalid parameter.
    pub param_index: u32,
    /// Exact invariant that failed validation.
    pub reason: InvalidArgReason,
}

/// Safe descriptor of a lent C slice `{ size_t len; const T *items; }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LentSliceDesc {
    /// Declared element count.
    pub len: usize,
    /// `true` iff the incoming C pointer is `NULL`.
    pub is_null: bool,
}

/// Safe descriptor of a lent C string `{ size_t len; const char *ptr; }` with
/// its backing bytes (including the trailing byte at index `len`, if present).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LentStrDesc<'a> {
    /// Logical UTF-8 byte length (excluding trailing NUL; embedded NULs permitted).
    pub len: usize,
    /// `true` iff `ptr == NULL`.
    pub is_null: bool,
    /// Borrowed backing bytes of length `>= len + 1` when `ptr` is valid.
    pub raw_with_nul: &'a [u8],
}

/// Validates that a lent C slice never carries `len > 0` with a `NULL` pointer.
pub const fn validate_lent_slice(
    param_index: u32,
    slice: LentSliceDesc,
) -> Result<(), InvalidArgReport> {
    if slice.len > 0 && slice.is_null {
        return Err(InvalidArgReport {
            param_index,
            reason: InvalidArgReason::NullPointerWithNonZeroLen,
        });
    }
    Ok(())
}

/// Validates a lent `<prefix>_str`: non-NULL when `len > 0`, trailing NUL at
/// `ptr[len]`, and valid UTF-8 across `ptr[0..len]` (embedded U+0000 permitted).
pub fn validate_lent_str<'a>(
    param_index: u32,
    desc: LentStrDesc<'a>,
) -> Result<&'a str, InvalidArgReport> {
    if desc.len == 0 && desc.is_null {
        return Ok("");
    }
    if desc.is_null {
        return Err(InvalidArgReport {
            param_index,
            reason: InvalidArgReason::NullPointerWithNonZeroLen,
        });
    }
    let Some(nul_byte) = desc.raw_with_nul.get(desc.len) else {
        return Err(InvalidArgReport {
            param_index,
            reason: InvalidArgReason::MissingTrailingNul,
        });
    };
    if *nul_byte != 0 {
        return Err(InvalidArgReport {
            param_index,
            reason: InvalidArgReason::MissingTrailingNul,
        });
    }
    std::str::from_utf8(&desc.raw_with_nul[..desc.len]).map_err(|_| InvalidArgReport {
        param_index,
        reason: InvalidArgReason::InvalidUtf8,
    })
}

/// Validates that `keys` are strictly ascending under `cmp` (zero duplicates, zero inversions).
pub fn validate_ascending_keys<T, F>(
    param_index: u32,
    keys: &[T],
    mut cmp: F,
) -> Result<(), InvalidArgReport>
where
    F: FnMut(&T, &T) -> Ordering,
{
    for pair in keys.windows(2) {
        if cmp(&pair[0], &pair[1]) != Ordering::Less {
            return Err(InvalidArgReport {
                param_index,
                reason: InvalidArgReason::UnsortedOrDuplicateKeys,
            });
        }
    }
    Ok(())
}

/// Validates that an incoming C tagged-union discriminant `tag` belongs to `valid_tags`.
pub fn validate_union_tag(
    param_index: u32,
    tag: i128,
    valid_tags: &[i128],
) -> Result<(), InvalidArgReport> {
    if valid_tags.contains(&tag) {
        Ok(())
    } else {
        Err(InvalidArgReport {
            param_index,
            reason: InvalidArgReason::InvalidUnionTag,
        })
    }
}
