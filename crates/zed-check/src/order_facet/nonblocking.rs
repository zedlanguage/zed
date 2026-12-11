//! `@nonblocking` / `f::blocking` monotone lattice, FFI `Assumed(site)` grading,
//! implicit `with release(f)` blocking inheritance, and port descriptor validation
//! (`design/03-06 §6.7`, `crates/zed-check/src/ports.rs`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashSet, Hasher};
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Expr, ExprId};

use crate::effects::{EffectTable, is_builtin_or_unresolved_callee};
use crate::ports::{PortSpec, check_port_descriptor};

use super::{E_NONBLOCKING_ASSUMED_STRICT, E_NONBLOCKING_VIOLATION};

/// Specific reason a live expression or callable may block (`design/03-06 §6.7`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BlockingReason {
    /// Blocking port read, write, push, or stream operation.
    BlockingPortOp(String),
    /// `@foreign` declaration lacking `@nonblocking` or `@stateless`.
    UnannotatedForeign(String),
    /// Implicit last-use `with release(f)` handler whose callee `f` may block.
    BlockingReleaseHandler(String),
    /// Transitive live call to a blocking Zed function.
    BlockingCallee(String),
}

impl BlockingReason {
    /// Formats a concise diagnostic description of this blocking source.
    #[must_use]
    pub fn describe(&self) -> String {
        match self {
            Self::BlockingPortOp(p) => format!("blocking port operation `{p}`"),
            Self::UnannotatedForeign(f) => {
                format!("`@foreign` function `{f}` lacks `@nonblocking` / `@stateless`")
            }
            Self::BlockingReleaseHandler(r) => {
                format!("implicit last-use release handler `{r}` may block")
            }
            Self::BlockingCallee(c) => format!("blocking callee `{c}`"),
        }
    }

    fn write_hash(&self, h: &mut Hasher) {
        let (tag, name) = match self {
            Self::BlockingPortOp(s) => (1, s.as_str()),
            Self::UnannotatedForeign(s) => (2, s.as_str()),
            Self::BlockingReleaseHandler(s) => (3, s.as_str()),
            Self::BlockingCallee(s) => (4, s.as_str()),
        };
        h.write_tag(tag);
        h.write_str(name);
    }
}

/// Three-level monotone `@nonblocking` verification lattice (`design/03-06 §6.7`):
/// `Nonblocking < AssumedNonblocking < Blocking`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum NonblockingStatus {
    /// Statically verified nonblocking along every live path.
    #[default]
    Nonblocking,
    /// Relies on a `@foreign @nonblocking` / `@foreign @stateless` declaration
    /// (`Assumed(site)` grade; rejected under `--strict` when configured).
    AssumedNonblocking {
        /// Name of the foreign declaration carrying the assumed nonblocking claim.
        foreign_name: String,
        /// Source span of the foreign declaration site.
        span: Span,
    },
    /// Directly or transitively reaches a blocking port or FFI operation on a live path.
    Blocking {
        /// Root blocking cause.
        reason: BlockingReason,
        /// Source span of the blocking site.
        span: Span,
    },
}

impl NonblockingStatus {
    /// Returns `true` iff this status is [`Self::Blocking`].
    #[must_use]
    pub const fn is_blocking(&self) -> bool {
        matches!(self, Self::Blocking { .. })
    }

    /// Returns `true` iff this status is [`Self::AssumedNonblocking`].
    #[must_use]
    pub const fn is_assumed(&self) -> bool {
        matches!(self, Self::AssumedNonblocking { .. })
    }

    /// Lattice join (`Nonblocking < AssumedNonblocking < Blocking`).
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Blocking { .. }, _) => self.clone(),
            (_, Self::Blocking { .. }) => other.clone(),
            (Self::AssumedNonblocking { .. }, _) => self.clone(),
            (_, Self::AssumedNonblocking { .. }) => other.clone(),
            (Self::Nonblocking, Self::Nonblocking) => Self::Nonblocking,
        }
    }

    /// Joins `other` into `self` in-place, returning `true` iff the rank strictly increased.
    pub fn join_in_place(&mut self, other: &Self) -> bool {
        if self.rank() >= other.rank() {
            return false;
        }
        *self = other.clone();
        true
    }

    const fn rank(&self) -> u8 {
        match self {
            Self::Nonblocking => 0,
            Self::AssumedNonblocking { .. } => 1,
            Self::Blocking { .. } => 2,
        }
    }

    /// Writes a canonical interner-independent representation into `h`.
    pub fn write_hash(&self, h: &mut Hasher) {
        match self {
            Self::Nonblocking => h.write_tag(0),
            Self::AssumedNonblocking { foreign_name, .. } => {
                h.write_tag(1);
                h.write_str(foreign_name);
            }
            Self::Blocking { reason, .. } => {
                h.write_tag(2);
                reason.write_hash(h);
            }
        }
    }
}

/// Structured `@nonblocking` violation emitted with live call-chain witness.
#[derive(Clone, Debug)]
pub struct NonblockingViolation {
    /// Enclosing `@nonblocking` function name.
    pub fn_name: String,
    /// Declaration span of the `@nonblocking` function.
    pub fn_span: Span,
    /// Live call chain from the `@nonblocking` function to the blocking site.
    pub call_chain: Vec<String>,
    /// Observed status (`Blocking` or `AssumedNonblocking` under `--strict`).
    pub status: NonblockingStatus,
    /// Formatted compiler diagnostic.
    pub diag: DiagDoc,
}

/// Validates a port descriptor's `@nonblocking` and overflow contract via the
/// shared [`check_port_descriptor`] routine in `crate::ports`.
#[must_use]
pub fn check_nonblocking_port_policy(
    port: &PortSpec,
    in_nonblocking_fn: bool,
    interner: &Interner,
) -> Vec<DiagDoc> {
    check_port_descriptor(port, in_nonblocking_fn, interner)
}

/// Extracted `@nonblocking` / `@stateless` / `@foreign` / `@pure` / `@cryptosafe` flags on a declaration.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct DeclNonblockingFlags {
    pub(super) declared_nonblocking: bool,
    pub(super) is_foreign: bool,
    pub(super) declared_pure: bool,
    pub(super) declared_cryptosafe: bool,
}

pub(super) fn extract_decl_nonblocking_flags(
    annots: &[Annot],
    interner: &Interner,
) -> DeclNonblockingFlags {
    let mut out = DeclNonblockingFlags::default();
    for a in annots {
        match interner.resolve(a.name) {
            Some("nonblocking" | "stateless") => out.declared_nonblocking = true,
            Some("foreign") => out.is_foreign = true,
            Some("pure") => out.declared_pure = true,
            Some("cryptosafe") => out.declared_cryptosafe = true,
            _ => {}
        }
    }
    out
}

/// Checks whether a bound port expression explicitly declares `@nonblocking`
/// with a non-blocking overflow policy (`#full`, `#dropOldest`, `#dropNewest`).
#[must_use]
pub(super) fn expr_declares_nonblocking_port(
    ast: &AstArena,
    mut cur: ExprId,
    interner: &Interner,
) -> bool {
    let mut has_nb = false;
    let mut has_nonblock_overflow = false;
    while let Some(Expr::WithFacet { base, facet, args }) = ast.expr(cur) {
        match interner.resolve(*facet) {
            Some("nonblocking") => has_nb = true,
            Some("overflow" | "bound") => {
                for arg in args {
                    if let Some(v) = arg.value
                        && let Some(Expr::Atom(s) | Expr::Name(s)) = ast.expr(v)
                        && matches!(
                            interner.resolve(*s),
                            Some("full" | "dropOldest" | "dropNewest")
                        )
                    {
                        has_nonblock_overflow = true;
                    }
                }
            }
            _ => {}
        }
        cur = *base;
    }
    has_nb && has_nonblock_overflow
}

/// Extracts an explicit `with release(handler)` target expression if present.
#[must_use]
pub(super) fn extract_release_handler_expr(
    ast: &AstArena,
    mut cur: ExprId,
    interner: &Interner,
) -> Option<ExprId> {
    while let Some(Expr::WithFacet { base, facet, args }) = ast.expr(cur) {
        if interner.resolve(*facet) == Some("release") {
            return args.first().and_then(|a| a.value);
        }
        cur = *base;
    }
    None
}

/// Classifies direct blocking operations on a single live AST expression
/// (`design/03-06 §6.7`: every port op can block unless explicitly nonblocking).
#[must_use]
pub(super) fn direct_expr_blocking(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    effects: &EffectTable,
    nonblocking_ports: &FastHashSet<DefId>,
    eid: ExprId,
    interner: &Interner,
) -> NonblockingStatus {
    let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let Some(expr) = ast.expr(eid) else {
        return NonblockingStatus::Nonblocking;
    };
    match expr {
        Expr::Call { callee, .. } => {
            if let Some(Expr::Name(sym)) = ast.expr(*callee)
                && is_builtin_or_unresolved_callee(resolved, *callee)
                && let Some(name) = interner.resolve(*sym)
                && is_blocking_builtin_name(name)
            {
                return NonblockingStatus::Blocking {
                    reason: BlockingReason::BlockingPortOp(name.to_owned()),
                    span,
                };
            }
        }
        Expr::Field { field, .. } | Expr::SafeField { field, .. } => {
            if let Some(fname) = interner.resolve(*field)
                && matches!(fname, "stdin" | "files" | "dir" | "signals")
                && effects.expr_reads_external(eid)
            {
                return NonblockingStatus::Blocking {
                    reason: BlockingReason::BlockingPortOp(fname.to_owned()),
                    span,
                };
            }
        }
        Expr::ReadFacet { facet, .. } => {
            if let Some(fname) = interner.resolve(*facet)
                && matches!(fname, "files" | "dir" | "stdin" | "bytes")
                && effects.expr_reads_external(eid)
            {
                return NonblockingStatus::Blocking {
                    reason: BlockingReason::BlockingPortOp(format!("::{fname}")),
                    span,
                };
            }
        }
        Expr::Name(sym) => {
            if let Some(Resolution::Single(d)) = resolved.expr_resolution(eid)
                && !nonblocking_ports.contains(d)
                && !effects.expr_effects(eid).is_pure()
            {
                let name = interner.resolve(*sym).unwrap_or("port");
                return NonblockingStatus::Blocking {
                    reason: BlockingReason::BlockingPortOp(name.to_owned()),
                    span,
                };
            }
        }
        _ => {}
    }
    NonblockingStatus::Nonblocking
}

pub(super) fn is_blocking_builtin_name(name: &str) -> bool {
    matches!(
        name,
        "print"
            | "println"
            | "eprint"
            | "eprintln"
            | "readLine"
            | "readFile"
            | "writeFile"
            | "readBytes"
            | "writeBytes"
            | "readFileBytes"
            | "writeFileBytes"
            | "deleteFile"
            | "removeFile"
            | "mkdir"
            | "rmdir"
            | "readDir"
            | "connect"
            | "listen"
            | "spawn"
            | "run"
            | "osSpawn"
            | "sleep"
            | "storeRead"
            | "storeGet"
            | "storeWrite"
            | "storeDelete"
            | "storeCommit"
            | "storeRollback"
            | "now"
            | "wallTime"
            | "systemZone"
            | "clock"
            | "randomBytes"
    )
}

pub(super) fn make_nonblocking_violation(
    fn_name: &str,
    fn_span: Span,
    call_chain: Vec<String>,
    status: NonblockingStatus,
) -> NonblockingViolation {
    let chain_txt = call_chain.join(" -> ");
    let diag = if let NonblockingStatus::AssumedNonblocking { foreign_name, span } = &status {
        DiagDoc::error(
            E_NONBLOCKING_ASSUMED_STRICT,
            *span,
            format!(
                "`@nonblocking` function `{fn_name}` relies on unverified `Assumed` FFI `@nonblocking` claim on `{foreign_name}` under `--strict` via `{chain_txt}`"
            ),
        )
        .with_secondary_label(fn_span, format!("`{fn_name}` declared `@nonblocking` here"))
        .with_note("under `--strict`, replace assumed foreign `@nonblocking` calls with verified Zed code or disable strict assumed refusal")
    } else {
        let (desc, sp) = match &status {
            NonblockingStatus::Blocking { reason, span } => (reason.describe(), *span),
            _ => ("blocking operation".to_owned(), fn_span),
        };
        DiagDoc::error(
            E_NONBLOCKING_VIOLATION,
            sp,
            format!("`@nonblocking` function `{fn_name}` reaches {desc} via `{chain_txt}`"),
        )
        .with_secondary_label(fn_span, format!("`{fn_name}` declared `@nonblocking` here"))
        .with_note("use a `@nonblocking` port with non-blocking overflow (`#full`/`#dropOldest`/`#dropNewest`), mark pure FFI `@stateless`, or remove `@nonblocking`")
    };
    NonblockingViolation {
        fn_name: fn_name.to_owned(),
        fn_span,
        call_chain,
        status,
        diag,
    }
}
