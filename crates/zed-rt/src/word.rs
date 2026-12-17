//! C-ABI 16-byte tagged [`Word`] representation and zero-allocation scalar operations.

use std::cmp::Ordering;

/// Canonical quiet NaN bit pattern for `f64` values stored in [`Word`].
pub const CANON_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Tag discriminants for [`Word`].
pub mod tag {
    /// Unit `()`.
    pub const UNIT: u64 = 0;
    /// Boolean (`0` = false, `1` = true).
    pub const BOOL: u64 = 1;
    /// Signed 64-bit integer stored inline in `payload`.
    pub const INT: u64 = 2;
    /// IEEE-754 `f64` (with canonical quiet NaN) stored as raw bits in `payload`.
    pub const F64: u64 = 3;
    /// Non-null pointer to an [`crate::RcHeader`]-prefixed RC heap object.
    pub const HEAP_PTR: u64 = 4;
    /// Bare failure/status atom identifier (`u32`) stored inline in `payload`.
    pub const ATOM: u64 = 5;
    /// Alias for [`ATOM`] preserving compatibility with runtime failure sentinels.
    pub const ERR: u64 = ATOM;
    /// Inline small UTF-8 string (`0..=14` bytes packed into the 16-byte [`super::Word`]).
    ///
    /// Byte 0 of `Word::tag` is `SMALL_STR` (`6`), byte 1 is the byte length `0..=14`,
    /// bytes 2..8 of `Word::tag` hold UTF-8 bytes `0..6`, and `Word::payload` holds
    /// UTF-8 bytes `6..14` (zero-padded for unused trailing slots).
    pub const SMALL_STR: u64 = 6;
    /// Inline small immutable byte sequence (`0..=14` bytes packed into the 16-byte [`super::Word`]).
    ///
    /// Uses the identical canonical zero-padded layout as [`SMALL_STR`] with byte 0 set to `7`.
    pub const SMALL_BYTES: u64 = 7;
}

/// Maximum byte length stored inline inside a 16-byte [`Word`] without heap allocation.
pub const SMALL_INLINE_CAP: usize = 14;

/// Built-in runtime failure atom identifiers (`u32`).
pub mod builtin_atom {
    /// Division or remainder by zero (`#divByZero`).
    pub const DIV_BY_ZERO: u32 = 1;
    /// Signed integer arithmetic overflow (`#intOverflow`).
    pub const INT_OVERFLOW: u32 = 2;
    /// Index out of valid bounds (`#outOfBounds`).
    pub const OUT_OF_BOUNDS: u32 = 3;
    /// Key or element not present (`#notFound`).
    pub const NOT_FOUND: u32 = 4;
    /// Recursion depth guard tripped (`#stackOverflow`).
    pub const STACK_OVERFLOW: u32 = 5;
    /// Runtime value tag mismatch (`#typeMismatch`).
    pub const TYPE_MISMATCH: u32 = 6;
    /// Heap memory limit exceeded or OS allocation failed (`#allocFailed`).
    pub const ALLOC_FAILED: u32 = 7;
    /// Alias for [`ALLOC_FAILED`] matching `#outOfMemory` resource limit checks.
    pub const OUT_OF_MEMORY: u32 = ALLOC_FAILED;
    /// Non-UTF-8 byte slice or non-character split boundary (`#invalidUtf8`).
    pub const INVALID_UTF8: u32 = 8;
    /// Closure called with mismatched argument count (`#arityMismatch`).
    pub const ARITY_MISMATCH: u32 = 9;
    /// Wall-clock duration or step budget exceeded (`#timeout`).
    pub const TIMEOUT: u32 = 10;
    /// Attempted port operation without an explicit capability grant (`#permissionDenied`).
    pub const PERMISSION_DENIED: u32 = 11;
    /// Underlying operating-system or virtual port I/O error (`#ioError`).
    pub const IO_ERROR: u32 = 12;
    /// Replayed execution diverged from the recorded trace (`#replayMismatch`).
    pub const REPLAY_MISMATCH: u32 = 13;
    /// Resource limit configuration was negative, malformed, or overflowed (`#invalidLimit`).
    pub const INVALID_LIMIT: u32 = 14;
    /// Canonical success status atom (`#ok`).
    pub const OK: u32 = 15;
    /// Bounded port buffer rejected a push under `#full` overflow policy (`#full`).
    pub const FULL: u32 = 16;
    /// Circuit breaker is open and fast-failed the port operation (`#breakerOpen`).
    pub const BREAKER_OPEN: u32 = 17;
    /// Port resilience policy or store catalog violated its declared contract (`#contractMismatch`).
    pub const CONTRACT_MISMATCH: u32 = 18;
    /// Transactional store write violated a uniqueness constraint (`#collision`).
    pub const COLLISION: u32 = 19;
    /// Canonical `IoReason` atom alias for `#notFound` (reuses [`NOT_FOUND`]).
    pub const IO_NOT_FOUND: u32 = NOT_FOUND;
    /// Target path is not a regular file (`#notAFile`, `design/03-06 §6.2`).
    pub const IO_NOT_A_FILE: u32 = 20;
    /// Target path component is not a directory (`#notADirectory`).
    pub const IO_NOT_A_DIRECTORY: u32 = 21;
    /// Operating system denied the requested file or port operation (`#denied`).
    pub const IO_DENIED: u32 = 22;
    /// Target file or directory already exists (`#exists`).
    pub const IO_EXISTS: u32 = 23;
    /// Resource or device is transiently busy (`#busy`, retryable).
    pub const IO_BUSY: u32 = 24;
    /// Underlying filesystem or quota has no remaining space (`#noSpace`).
    pub const IO_NO_SPACE: u32 = 25;
    /// Operating-system descriptor or resource limit reached (`#limit`, retryable).
    pub const IO_LIMIT: u32 = 26;
    /// File, message, or payload exceeds OS size limits (`#tooLarge`).
    pub const IO_TOO_LARGE: u32 = 27;
    /// Malformed or illegal OS path or filename (`#badName`).
    pub const IO_BAD_NAME: u32 = 28;
    /// Target binary cannot be executed (`#notExecutable`).
    pub const IO_NOT_EXECUTABLE: u32 = 29;
    /// Remote peer actively refused the connection (`#refused`, retryable).
    pub const IO_REFUSED: u32 = 30;
    /// Network or host destination is unreachable (`#unreachable`, retryable).
    pub const IO_UNREACHABLE: u32 = 31;
    /// Established connection or pipe was lost mid-transfer (`#lost`, retryable).
    pub const IO_LOST: u32 = 32;
    /// Hardware or underlying I/O device error (`#deviceError`).
    pub const IO_DEVICE_ERROR: u32 = 33;
    /// Requested OS operation is unsupported on this host or filesystem (`#unsupported`).
    pub const IO_UNSUPPORTED: u32 = 34;
    /// Unclassified OS error carrying its numeric platform code (`#other(code: int)`).
    pub const IO_OTHER: u32 = 35;
    /// Non-finite IEEE float (`NaN` or `±Inf`) passed to `int(x)` (`#notFinite`).
    pub const NOT_FINITE: u32 = 36;
    /// Empty stream or queue (`#empty`).
    pub const EMPTY: u32 = 37;
    /// Token-bucket rate limiter rejected the call (`#rateLimited`).
    pub const RATE_LIMITED: u32 = 38;
    /// Hardware PMU counter unavailable, denied by capability, or invalid handle (`#pmuUnavailable`).
    pub const PMU_UNAVAILABLE: u32 = 39;
    /// Hardware PMU counter was kernel-multiplexed
    /// (`time_running == 0 || time_running != time_enabled`, `#pmuMultiplexed`).
    pub const PMU_MULTIPLEXED: u32 = 40;
}

/// C-ABI 16-byte tagged value word passed between generated native code and `zed-rt`.
///
/// Immediate scalars (`Unit`, `Bool`, `Int`, `F64`, bare `Atom`) live inline with
/// zero heap allocation. Heap-allocated objects (`BigInt`, `Rope`, `Tuple`, `Array`,
/// `AtomPayload`, `Closure`, collections, ranges, records) store an exposed pointer
/// to their [`crate::RcHeader`].
///
/// Raw fields are crate-private so safe Rust outside `zed-rt` cannot forge arbitrary
/// heap pointers or non-canonical scalar bit patterns; use [`Word::tag`],
/// [`Word::payload_bits`], safe scalar constructors, or [`crate::OwnedWord`].
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Word {
    /// Value discriminant tag (see [`tag`]).
    pub(crate) tag: u64,
    /// Immediate scalar bits or raw [`crate::RcHeader`] pointer address.
    pub(crate) payload: u64,
}

const _: () = {
    assert!(std::mem::size_of::<Word>() == 16);
    assert!(std::mem::align_of::<Word>() == 8);
};

impl Word {
    /// Constructs the unit value `()`.
    #[must_use]
    #[inline(always)]
    pub const fn unit() -> Self {
        Self {
            tag: tag::UNIT,
            payload: 0,
        }
    }

    /// Constructs a boolean value word.
    #[must_use]
    #[inline(always)]
    pub const fn bool(value: bool) -> Self {
        Self {
            tag: tag::BOOL,
            payload: value as u64,
        }
    }

    /// Constructs an inline 64-bit signed integer word.
    #[must_use]
    #[inline(always)]
    pub const fn int(value: i64) -> Self {
        Self {
            tag: tag::INT,
            payload: value.cast_unsigned(),
        }
    }

    /// Constructs a canonical-NaN IEEE-754 `f64` word.
    #[must_use]
    pub fn f64(value: f64) -> Self {
        let bits = if value.is_nan() {
            CANON_NAN_BITS
        } else {
            value.to_bits()
        };
        Self {
            tag: tag::F64,
            payload: bits,
        }
    }

    /// Constructs a bare failure/tag atom word (`#atom`).
    #[must_use]
    #[inline(always)]
    pub const fn atom(id: u32) -> Self {
        Self {
            tag: tag::ATOM,
            payload: id as u64,
        }
    }

    /// Reconstructs a [`Word`] from raw C-ABI `(tag, payload)` register halves,
    /// canonicalizing `F64` NaN bit patterns, `Bool`, `Unit`, bare `Atom`, and
    /// inline `SmallString`/`SmallBytes` payloads.
    ///
    /// # Safety
    /// - If `tag == tag::HEAP_PTR`, `payload` must be an exposed pointer address to a live
    ///   [`crate::RcHeader`] owned by the calling [`crate::RtHeap`].
    /// - If `(tag & 0xFF) == tag::SMALL_STR`, the inline `len` bytes must be valid UTF-8.
    #[expect(
        unsafe_code,
        reason = "unsafe-contract FFI Word constructor from raw register halves"
    )]
    #[must_use]
    #[inline(always)]
    pub const unsafe fn from_raw_parts(tag: u64, payload: u64) -> Self {
        if tag == tag::INT || tag == tag::HEAP_PTR {
            return Self { tag, payload };
        }
        let low = tag & 0xFF;
        if low == tag::SMALL_STR || low == tag::SMALL_BYTES {
            let len = ((tag >> 8) & 0xFF) as usize;
            if len <= SMALL_INLINE_CAP {
                return Self::canonicalize_small_inline(tag, payload, len);
            }
        }
        let canon = match tag {
            tag::UNIT => 0,
            tag::BOOL => (payload != 0) as u64,
            tag::ATOM => (payload as u32) as u64,
            tag::F64 => {
                if f64::from_bits(payload).is_nan() {
                    CANON_NAN_BITS
                } else {
                    payload
                }
            }
            _ => payload,
        };
        Self {
            tag,
            payload: canon,
        }
    }

    /// Returns the raw discriminant tag of this word.
    #[must_use]
    #[inline(always)]
    pub const fn tag(self) -> u64 {
        self.tag
    }

    /// Returns the raw payload bits of this word.
    #[must_use]
    #[inline(always)]
    pub const fn payload(self) -> u64 {
        self.payload
    }

    /// Returns the raw payload bits of this word (alias for [`Word::payload`]).
    #[must_use]
    #[inline(always)]
    pub const fn payload_bits(self) -> u64 {
        self.payload
    }

    /// Constructs a heap-pointer word from an exposed non-zero header address.
    #[must_use]
    pub(crate) const fn from_addr(addr: usize) -> Self {
        Self {
            tag: tag::HEAP_PTR,
            payload: addr as u64,
        }
    }

    /// Returns `true` if this word is `()`.
    #[must_use]
    pub const fn is_unit(self) -> bool {
        self.tag == tag::UNIT
    }

    /// Returns `true` if this word is a boolean.
    #[must_use]
    pub const fn is_bool(self) -> bool {
        self.tag == tag::BOOL
    }

    /// Returns `true` if this word is an inline `i64`.
    #[must_use]
    pub const fn is_int(self) -> bool {
        self.tag == tag::INT
    }

    /// Returns `true` if this word is an inline `f64`.
    #[must_use]
    pub const fn is_f64(self) -> bool {
        self.tag == tag::F64
    }

    /// Returns `true` if this word is a bare atom.
    #[must_use]
    pub const fn is_atom(self) -> bool {
        self.tag == tag::ATOM
    }

    /// Returns `true` if this word references an RC-managed heap object.
    #[must_use]
    #[inline(always)]
    pub const fn is_heap_ptr(self) -> bool {
        self.tag == tag::HEAP_PTR && self.payload != 0
    }

    /// Returns `true` if this word is an immediate scalar requiring no RC operations.
    #[must_use]
    #[inline(always)]
    pub const fn is_scalar(self) -> bool {
        self.tag != tag::HEAP_PTR
    }

    /// Extracts an inline `i64` if tagged [`tag::INT`].
    #[must_use]
    pub const fn as_int(self) -> Option<i64> {
        if self.tag == tag::INT {
            Some(self.payload.cast_signed())
        } else {
            None
        }
    }

    /// Extracts a `bool` if tagged [`tag::BOOL`].
    #[must_use]
    pub const fn as_bool(self) -> Option<bool> {
        if self.tag == tag::BOOL {
            Some(self.payload != 0)
        } else {
            None
        }
    }

    /// Extracts an `f64` if tagged [`tag::F64`].
    #[must_use]
    pub fn as_f64(self) -> Option<f64> {
        if self.tag == tag::F64 {
            Some(f64::from_bits(self.payload))
        } else {
            None
        }
    }

    /// Extracts a bare atom ID if tagged [`tag::ATOM`].
    #[must_use]
    pub const fn as_atom(self) -> Option<u32> {
        if self.tag == tag::ATOM {
            Some(self.payload as u32)
        } else {
            None
        }
    }

    /// Returns the raw header address if tagged [`tag::HEAP_PTR`] and non-zero.
    #[must_use]
    pub(crate) const fn heap_addr(self) -> Option<usize> {
        if self.tag == tag::HEAP_PTR && self.payload != 0 {
            Some(self.payload as usize)
        } else {
            None
        }
    }

    /// Checked inline `i64` addition, returning `#intOverflow` or `#typeMismatch` atom on error.
    #[must_use]
    pub const fn add_i64(self, rhs: Self) -> Self {
        match (self.as_int(), rhs.as_int()) {
            (Some(a), Some(b)) => match a.checked_add(b) {
                Some(sum) => Self::int(sum),
                None => Self::atom(builtin_atom::INT_OVERFLOW),
            },
            _ => Self::atom(builtin_atom::TYPE_MISMATCH),
        }
    }

    /// Checked inline `i64` subtraction, returning `#intOverflow` or `#typeMismatch` atom on error.
    #[must_use]
    pub const fn sub_i64(self, rhs: Self) -> Self {
        match (self.as_int(), rhs.as_int()) {
            (Some(a), Some(b)) => match a.checked_sub(b) {
                Some(diff) => Self::int(diff),
                None => Self::atom(builtin_atom::INT_OVERFLOW),
            },
            _ => Self::atom(builtin_atom::TYPE_MISMATCH),
        }
    }

    /// Checked inline `i64` multiplication, returning `#intOverflow` or `#typeMismatch` atom on error.
    #[must_use]
    pub const fn mul_i64(self, rhs: Self) -> Self {
        match (self.as_int(), rhs.as_int()) {
            (Some(a), Some(b)) => match a.checked_mul(b) {
                Some(prod) => Self::int(prod),
                None => Self::atom(builtin_atom::INT_OVERFLOW),
            },
            _ => Self::atom(builtin_atom::TYPE_MISMATCH),
        }
    }

    /// Checked inline `i64` Euclidean division (`div`), returning
    /// `#divByZero`/`#intOverflow`/`#typeMismatch`.
    #[must_use]
    pub const fn div_i64(self, rhs: Self) -> Self {
        match (self.as_int(), rhs.as_int()) {
            (Some(_), Some(0)) => Self::atom(builtin_atom::DIV_BY_ZERO),
            (Some(a), Some(b)) => match a.checked_div_euclid(b) {
                Some(q) => Self::int(q),
                None => Self::atom(builtin_atom::INT_OVERFLOW),
            },
            _ => Self::atom(builtin_atom::TYPE_MISMATCH),
        }
    }

    /// Checked inline `i64` negation.
    #[must_use]
    pub const fn neg_i64(self) -> Self {
        match self.as_int() {
            Some(a) => match a.checked_neg() {
                Some(v) => Self::int(v),
                None => Self::atom(builtin_atom::INT_OVERFLOW),
            },
            None => Self::atom(builtin_atom::TYPE_MISMATCH),
        }
    }

    /// Inline IEEE-754 `f64` addition with canonical quiet NaN.
    #[must_use]
    pub fn add_f64(self, rhs: Self) -> Self {
        match (self.as_f64(), rhs.as_f64()) {
            (Some(a), Some(b)) => Self::f64(a + b),
            _ => Self::atom(builtin_atom::TYPE_MISMATCH),
        }
    }

    /// Inline IEEE-754 `f64` subtraction with canonical quiet NaN.
    #[must_use]
    pub fn sub_f64(self, rhs: Self) -> Self {
        match (self.as_f64(), rhs.as_f64()) {
            (Some(a), Some(b)) => Self::f64(a - b),
            _ => Self::atom(builtin_atom::TYPE_MISMATCH),
        }
    }

    /// Inline IEEE-754 `f64` multiplication with canonical quiet NaN.
    #[must_use]
    pub fn mul_f64(self, rhs: Self) -> Self {
        match (self.as_f64(), rhs.as_f64()) {
            (Some(a), Some(b)) => Self::f64(a * b),
            _ => Self::atom(builtin_atom::TYPE_MISMATCH),
        }
    }

    /// Inline IEEE-754 `f64` division with canonical quiet NaN.
    #[must_use]
    pub fn div_f64(self, rhs: Self) -> Self {
        match (self.as_f64(), rhs.as_f64()) {
            (Some(a), Some(b)) => Self::f64(a / b),
            _ => Self::atom(builtin_atom::TYPE_MISMATCH),
        }
    }

    /// Compares two inline `i64` words.
    #[must_use]
    pub fn cmp_i64(self, rhs: Self) -> Option<Ordering> {
        Some(self.as_int()?.cmp(&rhs.as_int()?))
    }

    /// Compares two inline `f64` words using IEEE-754 `total_cmp`.
    #[must_use]
    pub fn total_cmp_f64(self, rhs: Self) -> Option<Ordering> {
        Some(self.as_f64()?.total_cmp(&rhs.as_f64()?))
    }
}
