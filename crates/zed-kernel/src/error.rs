//! Typed error definitions and explicit built-in atom tables for the kernel.

use thiserror::Error;
use zed_intern::{Interner, SymId};

use crate::port::{Commutes, PureRegionKind};
use crate::term::{Prim, TermId};
use crate::value::Value;

/// Errors returned by the reference kernel evaluator.
///
/// Faults such as unbound variables, type mismatches, key collisions, fuel
/// exhaustion, and undefined fixpoint cycles are returned as `Err` rather than
/// failure atoms so `else` handlers cannot silently absorb them.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum KernelError {
    /// Referenced an out-of-bounds [`TermId`].
    #[error("unknown term id {0:?}")]
    InvalidTerm(TermId),
    /// Referenced an unbound variable.
    #[error("unbound variable {0:?}")]
    UnboundVar(SymId),
    /// Applied a primitive to values of incompatible kinds.
    #[error("type mismatch in primitive `{prim:?}`")]
    TypeMismatch {
        /// Primitive that failed.
        prim: Prim,
    },
    /// Applied a primitive or closure with the wrong number of arguments.
    #[error("arity mismatch: expected {expected}, got {got}")]
    ArityMismatch {
        /// Expected argument count.
        expected: usize,
        /// Actual argument count.
        got: usize,
    },
    /// Integer exponentiation exceeded the configured bit-width limit.
    #[error("integer exponentiation exceeded numeric bit limit")]
    ExponentOverflow,
    /// Evaluated a non-boolean condition in `if` or `gen` guard.
    #[error("expected boolean or failure atom in {context}")]
    InvalidCondition {
        /// Construct where the condition failed.
        context: &'static str,
    },
    /// Evaluated a `discard` selector that returned neither a boolean nor `#boundary`.
    #[error("discard selector must return bool or #boundary")]
    InvalidSelector,
    /// Attempted to call a value that is neither a closure nor a failure atom.
    #[error("cannot call non-function value")]
    NotCallable,
    /// Attempted to access a record field on a non-record or missing field.
    #[error("field access failed for symbol {0:?}")]
    MissingField(SymId),
    /// Two leaves landed on the same keypath in `reindex` or disjoint `union`.
    #[error("key collision at {key:?}")]
    KeyCollision {
        /// Colliding key or keypath.
        key: Value,
    },
    /// Fold depth exceeded the nesting depth of the source family.
    #[error("invalid fold depth {expected}: encountered leaf at depth {actual}")]
    InvalidDepth {
        /// Expected nesting depth.
        expected: u32,
        /// Actual depth reached.
        actual: u32,
    },
    /// Definedness `fix` stalled with demanded entries left undefined on a cycle.
    #[error("definedness fixpoint stalled with undefined cycle entries: {keys:?}")]
    UndefinedCycle {
        /// Sorted keys that remained undefined when progress stopped.
        keys: Vec<Value>,
    },
    /// Attempted to eagerly materialize or exhaustively consume an unbounded family.
    #[error("cannot exhaustively materialize unbounded family in `{0}`")]
    UnboundedFamily(&'static str),
    /// Explicit evaluation fuel budget was exhausted.
    #[error("evaluation fuel exhausted")]
    OutOfFuel,
    /// No `match` arm matched the scrutinee value.
    #[error("non-exhaustive match")]
    NonExhaustiveMatch,
    /// Disallowed port operation inside a pure region.
    #[error("port {port:?} (commutes={commutes:?}) is not allowed inside {region:?}")]
    DisallowedPortInPureRegion {
        /// Port symbol.
        port: SymId,
        /// Declared commutation class of the port.
        commutes: Commutes,
        /// Pure region kind where the operation was attempted.
        region: PureRegionKind,
    },
    /// A committed port push returned an ack other than the `#ok` already observed in `fix`.
    #[error("port {port:?} commit ack {ack:?} differs from observed #ok")]
    PortAckMismatch {
        /// Port symbol.
        port: SymId,
        /// Non-`#ok` acknowledgement returned at commit time.
        ack: Value,
    },
    /// Duplicate key written to a `#distinctKeys` port inside a pure region.
    #[error("duplicate key {key:?} written to #distinctKeys port {port:?}")]
    DistinctKeysCollision {
        /// Port symbol.
        port: SymId,
        /// Colliding key.
        key: Value,
    },
    /// Attempted to use an undeclared port.
    #[error("unknown port {0:?}")]
    UnknownPort(SymId),
    /// Invoked a kernel form whose runtime semantics belong to a later layer.
    #[error("kernel generator `{0}` is not yet runnable in the bootstrap evaluator")]
    NotYetRunnable(&'static str),
}

/// Well-known atom symbols injected explicitly by the caller (no global interner).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BuiltinAtoms {
    /// `#divByZero`
    pub div_by_zero: SymId,
    /// `#outOfBounds`
    pub out_of_bounds: SymId,
    /// `#notFound`
    pub not_found: SymId,
    /// `#empty`
    pub empty: SymId,
    /// `#none`
    pub none: SymId,
    /// `#errs`
    pub errs: SymId,
    /// `#boundary`
    pub boundary: SymId,
    /// `#invalid`
    pub invalid: SymId,
    /// `#ok`
    pub ok: SymId,
    /// `#full`
    pub full: SymId,
    /// `#ioError`
    pub io_error: SymId,
    /// `#collision`
    pub collision: SymId,
    /// `#assertEmpty`
    pub assert_empty: SymId,
    /// `#left`
    pub left: SymId,
    /// `#right`
    pub right: SymId,
    /// `#removed`
    pub removed: SymId,
    /// `#changed`
    pub changed: SymId,
    /// `#added`
    pub added: SymId,
    /// `#badEncoding`
    pub bad_encoding: SymId,
    /// `#notFinite`
    pub not_finite: SymId,
}

impl BuiltinAtoms {
    /// Interns all built-in kernel atom names into `interner`.
    #[must_use]
    pub fn from_interner(interner: &mut Interner) -> Self {
        Self {
            div_by_zero: interner.intern("divByZero"),
            out_of_bounds: interner.intern("outOfBounds"),
            not_found: interner.intern("notFound"),
            empty: interner.intern("empty"),
            none: interner.intern("none"),
            errs: interner.intern("errs"),
            boundary: interner.intern("boundary"),
            invalid: interner.intern("invalid"),
            ok: interner.intern("ok"),
            full: interner.intern("full"),
            io_error: interner.intern("ioError"),
            collision: interner.intern("collision"),
            assert_empty: interner.intern("assertEmpty"),
            left: interner.intern("left"),
            right: interner.intern("right"),
            removed: interner.intern("removed"),
            changed: interner.intern("changed"),
            added: interner.intern("added"),
            bad_encoding: interner.intern("badEncoding"),
            not_finite: interner.intern("notFinite"),
        }
    }
}
