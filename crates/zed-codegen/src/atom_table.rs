//! Built-in failure and structural tag atom table shared across Cranelift JIT
//! execution and standalone AOT `.rodata` embedding.

use zed_intern::Interner;
use zed_rt::builtin_atom;

/// Built-in failure and structural atom IDs used by JIT/AOT compiled code.
///
/// Defaults to [`zed_rt::builtin_atom`] constants for standalone ZIR execution
/// and can be populated from an [`Interner`] so `#divByZero`, `#outOfBounds`,
/// `#assertEmpty`, and related atoms match elaborated ZIR `ElseHandle` arms verbatim.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AtomTable {
    /// Interned ID for `#divByZero`.
    pub div_by_zero: u32,
    /// Interned ID for `#intOverflow`.
    pub int_overflow: u32,
    /// Interned ID for `#outOfBounds`.
    pub out_of_bounds: u32,
    /// Interned ID for `#invalid`.
    pub invalid: u32,
    /// Interned ID for `#stackOverflow`.
    pub stack_overflow: u32,
    /// Interned ID for `#typeMismatch`.
    pub type_mismatch: u32,
    /// Interned ID for `#arityMismatch`.
    pub arity_mismatch: u32,
    /// Interned ID for `#allocFailed`.
    pub alloc_failed: u32,
    /// Interned ID for `#errs`.
    pub errs: u32,
    /// Interned ID for `#stderr`.
    pub stderr_port: u32,
    /// Interned ID for `#notFound`.
    pub not_found: u32,
    /// Interned ID for `#empty`.
    pub empty: u32,
    /// Interned ID for `#invalidUtf8`.
    pub invalid_utf8: u32,
    /// Interned ID for `#timeout`.
    pub timeout: u32,
    /// Interned ID for `#permissionDenied`.
    pub permission_denied: u32,
    /// Interned ID for `#ioError`.
    pub io_error: u32,
    /// Interned ID for `#replayMismatch`.
    pub replay_mismatch: u32,
    /// Interned ID for `#invalidLimit`.
    pub invalid_limit: u32,
    /// Interned ID for `#stdout`.
    pub stdout_port: u32,
    /// Interned ID for `#stdin`.
    pub stdin_port: u32,
    /// Interned ID for `#stdio`.
    pub stdio_port: u32,
    /// Interned ID for `#clock`.
    pub clock_port: u32,
    /// Interned ID for `#assertEmpty`.
    pub assert_empty: u32,
    /// Interned ID for `#none`.
    pub none: u32,
    /// Interned ID for `#left`.
    pub left: u32,
    /// Interned ID for `#right`.
    pub right: u32,
    /// Interned ID for `#removed`.
    pub removed: u32,
    /// Interned ID for `#changed`.
    pub changed: u32,
    /// Interned ID for `#added`.
    pub added: u32,
    /// Interned ID for `#collision`.
    pub collision: u32,
    /// Interned ID for `#boundary`.
    pub boundary: u32,
    /// Interned ID for `#fuelExhausted`.
    pub fuel_exhausted: u32,
    /// Interned ID for `#badEncoding`.
    pub bad_encoding: u32,
    /// Interned ID for `#notFinite`.
    pub not_finite: u32,
    /// Interned ID for `#ok`.
    pub ok: u32,
    /// Interned ID for `#full`.
    pub full: u32,
    /// Interned ID for `#breakerOpen`.
    pub breaker_open: u32,
    /// Interned ID for `#contractMismatch`.
    pub contract_mismatch: u32,
    /// Interned ID for `#rateLimited`.
    pub rate_limited: u32,
    /// Interned ID for `#log`.
    pub log_port: u32,
    /// Interned ID for `#pmuUnavailable`.
    pub pmu_unavailable: u32,
    /// Interned ID for `#pmuMultiplexed`.
    pub pmu_multiplexed: u32,
}

impl Default for AtomTable {
    fn default() -> Self {
        Self {
            div_by_zero: builtin_atom::DIV_BY_ZERO,
            int_overflow: builtin_atom::INT_OVERFLOW,
            out_of_bounds: builtin_atom::OUT_OF_BOUNDS,
            invalid: builtin_atom::TYPE_MISMATCH,
            stack_overflow: builtin_atom::STACK_OVERFLOW,
            type_mismatch: builtin_atom::TYPE_MISMATCH,
            arity_mismatch: builtin_atom::ARITY_MISMATCH,
            alloc_failed: builtin_atom::ALLOC_FAILED,
            errs: builtin_atom::TYPE_MISMATCH,
            stderr_port: u32::MAX,
            not_found: builtin_atom::NOT_FOUND,
            empty: 16,
            invalid_utf8: builtin_atom::INVALID_UTF8,
            timeout: builtin_atom::TIMEOUT,
            permission_denied: builtin_atom::PERMISSION_DENIED,
            io_error: builtin_atom::IO_ERROR,
            replay_mismatch: builtin_atom::REPLAY_MISMATCH,
            invalid_limit: builtin_atom::INVALID_LIMIT,
            stdout_port: u32::MAX,
            stdin_port: u32::MAX,
            stdio_port: u32::MAX,
            clock_port: u32::MAX,
            assert_empty: 23,
            none: 24,
            left: 25,
            right: 26,
            removed: 27,
            changed: 28,
            added: 29,
            collision: 30,
            boundary: 31,
            fuel_exhausted: 32,
            bad_encoding: 33,
            not_finite: builtin_atom::NOT_FINITE,
            ok: builtin_atom::OK,
            full: builtin_atom::FULL,
            breaker_open: builtin_atom::BREAKER_OPEN,
            contract_mismatch: builtin_atom::CONTRACT_MISMATCH,
            rate_limited: builtin_atom::RATE_LIMITED,
            log_port: u32::MAX,
            pmu_unavailable: builtin_atom::PMU_UNAVAILABLE,
            pmu_multiplexed: builtin_atom::PMU_MULTIPLEXED,
        }
    }
}

impl AtomTable {
    /// Interns standard built-in failure and join atom names in `interner` so runtime
    /// errors carry the exact `SymId` IDs matched by elaborated `ElseHandle` arms.
    #[must_use]
    pub fn from_interner(interner: &mut Interner) -> Self {
        Self {
            div_by_zero: interner.intern("divByZero").0,
            int_overflow: interner.intern("intOverflow").0,
            out_of_bounds: interner.intern("outOfBounds").0,
            invalid: interner.intern("invalid").0,
            stack_overflow: interner.intern("stackOverflow").0,
            type_mismatch: interner.intern("typeMismatch").0,
            arity_mismatch: interner.intern("arityMismatch").0,
            alloc_failed: interner.intern("allocFailed").0,
            errs: interner.intern("errs").0,
            stderr_port: interner.intern("stderr").0,
            not_found: interner.intern("notFound").0,
            empty: interner.intern("empty").0,
            invalid_utf8: interner.intern("invalidUtf8").0,
            timeout: interner.intern("timeout").0,
            permission_denied: interner.intern("permissionDenied").0,
            io_error: interner.intern("ioError").0,
            replay_mismatch: interner.intern("replayMismatch").0,
            invalid_limit: interner.intern("invalidLimit").0,
            stdout_port: interner.intern("stdout").0,
            stdin_port: interner.intern("stdin").0,
            stdio_port: interner.intern("stdio").0,
            clock_port: interner.intern("clock").0,
            assert_empty: interner.intern("assertEmpty").0,
            none: interner.intern("none").0,
            left: interner.intern("left").0,
            right: interner.intern("right").0,
            removed: interner.intern("removed").0,
            changed: interner.intern("changed").0,
            added: interner.intern("added").0,
            collision: interner.intern("collision").0,
            boundary: interner.intern("boundary").0,
            fuel_exhausted: interner.intern("fuelExhausted").0,
            bad_encoding: interner.intern("badEncoding").0,
            not_finite: interner.intern("notFinite").0,
            ok: interner.intern("ok").0,
            full: interner.intern("full").0,
            breaker_open: interner.intern("breakerOpen").0,
            contract_mismatch: interner.intern("contractMismatch").0,
            rate_limited: interner.intern("rateLimited").0,
            log_port: interner.intern("log").0,
            pmu_unavailable: interner.intern("pmuUnavailable").0,
            pmu_multiplexed: interner.intern("pmuMultiplexed").0,
        }
    }

    /// Serializes this `#[repr(C)]` table into its exact 168-byte little-endian layout
    /// for embedding inside AOT `.rodata` sections.
    #[must_use]
    pub fn to_le_bytes(&self) -> [u8; 168] {
        let fields = [
            self.div_by_zero,
            self.int_overflow,
            self.out_of_bounds,
            self.invalid,
            self.stack_overflow,
            self.type_mismatch,
            self.arity_mismatch,
            self.alloc_failed,
            self.errs,
            self.stderr_port,
            self.not_found,
            self.empty,
            self.invalid_utf8,
            self.timeout,
            self.permission_denied,
            self.io_error,
            self.replay_mismatch,
            self.invalid_limit,
            self.stdout_port,
            self.stdin_port,
            self.stdio_port,
            self.clock_port,
            self.assert_empty,
            self.none,
            self.left,
            self.right,
            self.removed,
            self.changed,
            self.added,
            self.collision,
            self.boundary,
            self.fuel_exhausted,
            self.bad_encoding,
            self.not_finite,
            self.ok,
            self.full,
            self.breaker_open,
            self.contract_mismatch,
            self.rate_limited,
            self.log_port,
            self.pmu_unavailable,
            self.pmu_multiplexed,
        ];
        let mut out = [0u8; 168];
        for (idx, f) in fields.iter().enumerate() {
            let off = idx * 4;
            out[off..off + 4].copy_from_slice(&f.to_le_bytes());
        }
        out
    }
}
