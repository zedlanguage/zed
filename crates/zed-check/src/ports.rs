//! Static capability port typing, purity-region admission (`T-Port`),
//! `@nonblocking` / `OverflowPolicy` validation, `CommitStrength` retry/hedge
//! checking, unread failing acknowledgment bubbling, and linear
//! `mustConsume(by:, else:)` + `onAbort` verification (`R5-01a/port-types`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_intern::{Interner, SymId};
pub use zed_kernel::port::{Commutes, PureRegionKind};
use zed_span::Span;
use zed_types::{TypeArena, TypeId};

use crate::codec::{CheckedViaPort, CodecClass, CodecSpec, PortStreamType, ViaViewCheck};
pub use crate::ports_consume::{
    E_UNCONSUMED_RESOURCE, MustConsumeDecl, check_zir_must_consume, parse_must_consume_facet,
};

/// Diagnostic code emitted for invalid port purity, `@nonblocking`, overflow, or
/// commit-strength contract violations.
pub const E_PORT_CONTRACT: &str = "E_TYPE_MISMATCH";

/// Output port commit strength governing durability and retry/hedge legality
/// (`design/03-06 §6.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortCommitStrength {
    /// Wave-atomic transactional batches (`#transactional`).
    Transactional,
    /// Per-key retry-safe writes (`#idempotent(key)`).
    Idempotent,
    /// At-least-once streaming sink where emitted prefixes cannot be retracted (`#raw`).
    Raw,
}

impl PortCommitStrength {
    /// Returns `true` iff `retry(...)` and `hedge(...)` policies are permitted.
    #[must_use]
    pub const fn allows_retry_or_hedge(self) -> bool {
        matches!(self, Self::Transactional | Self::Idempotent)
    }

    /// Returns `true` iff unique-constraint remap collisions may discharge via `| #collision`.
    #[must_use]
    pub const fn allows_collision_discharge(self) -> bool {
        matches!(self, Self::Transactional)
    }
}

/// Static port buffer overflow policy (`design/03-06 §6.9`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortOverflowPolicy {
    /// Threadlessly suspend producer until space opens (`#block`).
    Block,
    /// Evict oldest unread entry (`#dropOldest`).
    DropOldest,
    /// Drop incoming entry (`#dropNewest`).
    DropNewest,
    /// Reject push immediately with `#full` acknowledgment (`#full`).
    Full,
}

impl PortOverflowPolicy {
    /// Canonical surface atom label.
    #[must_use]
    pub const fn as_atom(self) -> &'static str {
        match self {
            Self::Block => "#block",
            Self::DropOldest => "#dropOldest",
            Self::DropNewest => "#dropNewest",
            Self::Full => "#full",
        }
    }
}

/// Six normative port buffer kinds from `design/03-06 §6.9`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortKind {
    /// Pausable input (`stdin`, `files`, child `stdout`/`stderr`, socket `input`).
    PausableInput,
    /// Inbound connection listener (`listen`).
    Listen,
    /// Output sink (`stdout`, `stderr`, file write, child `stdin`, socket `output`, `log`).
    Output,
    /// Demand-driven call port (store, FFI, peer, `randomBytes`).
    Call,
    /// Non-pausing external source (`clock`, input devices, datagram socket).
    NonPausingSource,
    /// Process signal stream (`m.signals`).
    Signals,
}

impl PortKind {
    /// Default overflow policy for this port kind (`design/03-06 §6.9`).
    #[must_use]
    pub const fn default_overflow(self) -> Option<PortOverflowPolicy> {
        match self {
            Self::PausableInput | Self::Listen | Self::Output | Self::Call => {
                Some(PortOverflowPolicy::Block)
            }
            Self::NonPausingSource | Self::Signals => None,
        }
    }

    /// Returns `true` iff `policy` is permitted for this port kind.
    #[must_use]
    pub const fn permits_overflow(self, policy: PortOverflowPolicy) -> bool {
        match self {
            Self::PausableInput => matches!(
                policy,
                PortOverflowPolicy::Block
                    | PortOverflowPolicy::DropOldest
                    | PortOverflowPolicy::DropNewest
            ),
            Self::Listen => {
                matches!(
                    policy,
                    PortOverflowPolicy::Block | PortOverflowPolicy::DropNewest
                )
            }
            Self::Output => true,
            Self::Call => matches!(policy, PortOverflowPolicy::Block | PortOverflowPolicy::Full),
            Self::NonPausingSource => {
                matches!(
                    policy,
                    PortOverflowPolicy::DropOldest | PortOverflowPolicy::DropNewest
                )
            }
            Self::Signals => false,
        }
    }

    /// Returns `true` iff `with coalesce(...)` is allowed on this port kind.
    #[must_use]
    pub const fn permits_coalesce(self) -> bool {
        matches!(
            self,
            Self::PausableInput | Self::Listen | Self::NonPausingSource
        )
    }
}

/// Structural port interaction direction (`design/03-06 §6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortDirection {
    /// Push input stream (`Stream(T)`).
    InStream,
    /// Push output stream (`out <- v`).
    OutStream,
    /// Demand-driven pull port.
    Pull,
    /// Declarative stored collection (`with store(...)`).
    Store,
}

/// Behavior for unread failing acknowledgments (`design/03-06 §6.1`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortFailureAction {
    /// Unread failing ack bubbles out of the enclosing block (default).
    #[default]
    Bubble,
    /// Unread failing ack aborts the enclosing wave (`with failure(#abortWave)`).
    AbortWave,
}

/// Static capability port descriptor checked by `zed-check`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PortSpec {
    /// Interned port name.
    pub name: SymId,
    /// Structural direction (`InStream`, `OutStream`, `Pull`, `Store`).
    pub direction: PortDirection,
    /// Buffer/overflow classification (`design/03-06 §6.9`).
    pub kind: PortKind,
    /// Output durability and retry/hedge legality (`design/03-06 §6.1`).
    pub commit_strength: PortCommitStrength,
    /// Declared commutation class (`design/03-06 §6.6`).
    pub commutes: Commutes,
    /// Explicit overflow policy override (`None` = `kind.default_overflow()`).
    pub overflow: Option<PortOverflowPolicy>,
    /// Explicit buffer bound (`None` = compiler-derived `bound(#window)`).
    pub bound: Option<u64>,
    /// Whether `with coalesce(...)` is attached.
    pub has_coalesce: bool,
    /// Whether `@timeout(d)` is declared on this port.
    pub has_timeout: bool,
    /// Whether this port itself is `@nonblocking`.
    pub nonblocking: bool,
    /// Unread failing acknowledgment behavior (`Bubble` vs `AbortWave`).
    pub failure_action: PortFailureAction,
    /// `true` iff this port is the structured `log` sink.
    pub is_log: bool,
    /// Source span of the port declaration.
    pub span: Span,
}

impl PortSpec {
    /// Effective overflow policy after applying `kind.default_overflow()`.
    #[must_use]
    pub const fn effective_overflow(self) -> Option<PortOverflowPolicy> {
        match self.overflow {
            Some(p) => Some(p),
            None => self.kind.default_overflow(),
        }
    }

    /// Pairs this port descriptor with its wire element type `wire_ty` for `via` checking.
    #[must_use]
    pub const fn with_wire_type(self, wire_ty: TypeId) -> PortStreamType {
        PortStreamType {
            port: self,
            wire_ty,
        }
    }

    /// Attaches `codec` to this port via directional `port via codec` checking
    /// outside pure regions (`design/03-03 §3.8`).
    pub fn via_codec(
        self,
        wire_ty: TypeId,
        codec: &CodecSpec,
        required_class: Option<CodecClass>,
        arena: &mut TypeArena,
        interner: &mut Interner,
        via_span: Span,
    ) -> Result<CheckedViaPort, Vec<DiagDoc>> {
        let check = ViaViewCheck {
            port_stream: self.with_wire_type(wire_ty),
            codec,
            required_class,
            enclosing_pure_regions: &[],
            in_nonblocking_fn: self.nonblocking,
            handled_decode_atoms: &[],
            must_handle_decode_errors: false,
            via_span,
        };
        crate::codec::check_port_via_codec(&check, arena, interner)
    }
}

/// Validates static port admission inside enclosing pure regions (`T-Port`,
/// `design/03-01 §1.5`, `design/03-06 §6.6`) without an explicit key-injectivity
/// witness (fail-closed for `Commutes::DistinctKeys` inside `Fam`/`Reindex`/`Discard`).
pub fn check_port_purity(
    port: &PortSpec,
    enclosing_regions: &[PureRegionKind],
    is_push: bool,
    op_span: Span,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    check_port_purity_with_key_witness(port, enclosing_regions, is_push, false, op_span, interner)
}

/// Validates static port admission inside enclosing pure regions (`T-Port`,
/// `Law 23`, `T-Fold`, `T-Fix-Def`, `R5-03/ddg-static-gen-b` `F-11`):
/// - `Fam` / `Reindex` / `Discard`: requires `has_injective_key_witness == true`
///   for `Commutes::DistinctKeys`.
/// - `Fold` / `Fix`: restricts reads and writes strictly to `Commutes::All`
///   (plus `log` pushes).
pub fn check_port_purity_with_key_witness(
    port: &PortSpec,
    enclosing_regions: &[PureRegionKind],
    is_push: bool,
    has_injective_key_witness: bool,
    op_span: Span,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    let pname = interner.resolve(port.name).unwrap_or("port");
    for &region in enclosing_regions {
        let allowed = match region {
            PureRegionKind::Fam | PureRegionKind::Reindex | PureRegionKind::Discard => {
                (is_push && port.is_log)
                    || matches!(
                        port.commutes,
                        Commutes::All | Commutes::Keypath | Commutes::Interchangeable
                    )
                    || (port.commutes == Commutes::DistinctKeys && has_injective_key_witness)
            }
            PureRegionKind::Fold | PureRegionKind::Fix => {
                (is_push && port.is_log) || matches!(port.commutes, Commutes::All)
            }
        };
        if !allowed {
            let op_kind = if is_push { "push" } else { "read" };
            let note = if port.commutes == Commutes::DistinctKeys
                && matches!(
                    region,
                    PureRegionKind::Fam | PureRegionKind::Reindex | PureRegionKind::Discard
                ) {
                "supply a verified injective key expression witness for `commutes(#distinctKeys)` inside `fam`/`reindex`/`discard` (Law 23)"
            } else {
                "move non-commuting port I/O outside pure `fam`/`reindex`/`discard`/`fold`/`fix` regions or use a `commutes(#all)` port"
            };
            let doc = DiagDoc::error(
                E_PORT_CONTRACT,
                op_span,
                format!(
                    "port `{pname}` (`commutes({:?})`) is not permitted for `{op_kind}` inside pure `{region:?}` region",
                    port.commutes
                ),
            )
            .with_secondary_label(port.span, format!("port `{pname}` declared here"))
            .with_note(note);
            return Err(Box::new(doc));
        }
    }
    Ok(())
}

/// Validates `@nonblocking`, `OverflowPolicy`, `coalesce`, and buffer `bound`
/// contracts on `port` (`design/03-06 §§6.7, 6.9`).
#[must_use]
pub fn check_port_descriptor(
    port: &PortSpec,
    in_nonblocking_fn: bool,
    interner: &Interner,
) -> Vec<DiagDoc> {
    let pname = interner.resolve(port.name).unwrap_or("port");
    let mut diags = Vec::new();
    if matches!(port.bound, Some(0)) {
        diags.push(DiagDoc::error(
            E_PORT_CONTRACT,
            port.span,
            format!("port `{pname}` declares invalid `bound(0)`; buffer bound must be >= 1"),
        ));
    }
    if port.has_coalesce
        && (!matches!(port.direction, PortDirection::InStream) || !port.kind.permits_coalesce())
    {
        diags.push(DiagDoc::error(
            E_PORT_CONTRACT,
            port.span,
            format!("port `{pname}` cannot declare `coalesce`: event classes apply only to push input streams"),
        ));
    }
    if let Some(policy) = port.overflow
        && !port.kind.permits_overflow(policy)
    {
        diags.push(
            DiagDoc::error(
                E_PORT_CONTRACT,
                port.span,
                format!(
                    "overflow policy `{}` is not permitted for port `{pname}` (`{:?}`)",
                    policy.as_atom(),
                    port.kind
                ),
            )
            .with_note("see `design/03-06 §6.9` for permitted overflow policies per port kind"),
        );
    }
    if matches!(port.kind, PortKind::NonPausingSource)
        && port.overflow.is_none()
        && !port.has_coalesce
    {
        diags.push(
            DiagDoc::error(
                E_PORT_CONTRACT,
                port.span,
                format!(
                    "non-pausing source `{pname}` must declare an explicit overflow policy (`#dropOldest` / `#dropNewest`) or `coalesce`"
                ),
            )
            .with_note("non-pausing sources cannot block their external producer"),
        );
    }
    let blocks =
        !port.nonblocking || matches!(port.effective_overflow(), Some(PortOverflowPolicy::Block));
    if (in_nonblocking_fn || port.nonblocking) && blocks {
        let msg = if in_nonblocking_fn && !port.nonblocking {
            format!("blocking port `{pname}` cannot be used inside a `@nonblocking` function")
        } else {
            format!("`@nonblocking` port `{pname}` cannot use blocking overflow policy `#block`")
        };
        diags.push(
            DiagDoc::error(E_PORT_CONTRACT, port.span, msg)
                .with_note("choose a non-blocking overflow policy (`#full`, `#dropOldest`, `#dropNewest`) or remove `@nonblocking`"),
        );
    }
    diags
}

/// Validates that `retry(...)` or `hedge(...)` may attach to `port`, rejecting
/// `#raw` non-idempotent sinks (`design/03-06 §6.1`, `design/05-05 §6`).
pub fn check_retry_or_hedge_allowed(
    port: &PortSpec,
    op_span: Span,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    if port.commit_strength.allows_retry_or_hedge() {
        return Ok(());
    }
    let pname = interner.resolve(port.name).unwrap_or("port");
    Err(Box::new(DiagDoc::error(
        E_PORT_CONTRACT,
        op_span,
        format!(
            "`retry`/`hedge` refused on `#raw` port `{pname}` (`#contractMismatch`): only `#transactional` or `#idempotent` ports are retry-safe"
        ),
    )
    .with_secondary_label(port.span, format!("port `{pname}` has commit strength `#raw`"))
    .with_note("declare `#transactional` or `#idempotent(key)` commit strength before attaching `retry` or `hedge`")))
}

/// Inputs for checking unread failing push acknowledgments (`design/03-06 §6.1`).
#[derive(Clone, Debug)]
pub struct PushAckCheck {
    /// Target output port descriptor.
    pub port: PortSpec,
    /// `true` iff the push result is bound (`ack = out <- v`) and inspected by the caller.
    pub ack_is_read: bool,
    /// Failure atoms explicitly handled by an enclosing `else` handler.
    pub handled_atoms: Vec<SymId>,
    /// Failure atoms explicitly declared in the enclosing function's return union.
    pub declared_return_atoms: Vec<SymId>,
    /// Source span of the `out <- v` push statement.
    pub push_span: Span,
}

/// Computes the possible failing acknowledgment atoms of `out <- v` and verifies
/// unread failing acknowledgment bubbling (`design/03-06 §6.1`, `design/03-01 §1.5`).
///
/// - `#ioError` is always possible; `#timeout` is added when `port.has_timeout`;
///   `#full` is added when effective overflow is `PortOverflowPolicy::Full`.
/// - When `ack_is_read` is `true`, returns the full failure-atom set for caller inspection.
/// - When `ack_is_read` is `false` and `port.failure_action == PortFailureAction::AbortWave`,
///   failing acks abort the enclosing wave rather than bubbling (`Ok(Vec::new())`).
/// - Otherwise any unhandled/undeclared failing ack atom fails with `E_UNHANDLED_FAILURE`.
pub fn check_push_ack_bubbling(
    check: &PushAckCheck,
    interner: &mut Interner,
) -> Result<Vec<SymId>, Box<DiagDoc>> {
    let mut possible = vec![interner.intern("ioError")];
    if check.port.has_timeout {
        possible.push(interner.intern("timeout"));
    }
    if matches!(
        check.port.effective_overflow(),
        Some(PortOverflowPolicy::Full)
    ) {
        possible.push(interner.intern("full"));
    }
    if check.ack_is_read {
        return Ok(possible);
    }
    if matches!(check.port.failure_action, PortFailureAction::AbortWave) {
        return Ok(Vec::new());
    }
    let unhandled: Vec<SymId> = possible
        .iter()
        .copied()
        .filter(|a| !check.handled_atoms.contains(a) && !check.declared_return_atoms.contains(a))
        .collect();
    if unhandled.is_empty() {
        return Ok(Vec::new());
    }
    let pname = interner.resolve(check.port.name).unwrap_or("port");
    let names: Vec<String> = unhandled
        .iter()
        .map(|&a| format!("#{}", interner.resolve(a).unwrap_or("error")))
        .collect();
    let joined = names.join(" | ");
    let insert_end = Span::new(
        check.push_span.file,
        check.push_span.end,
        check.push_span.end,
    );
    let mut doc = DiagDoc::error(
        "E_UNHANDLED_FAILURE",
        check.push_span,
        format!("unread failing push acknowledgment on port `{pname}` may bubble {joined}"),
    )
    .with_secondary_label(check.port.span, format!("port `{pname}` declared here"))
    .with_note("bind the acknowledgment (`ack = port <- v`), handle it with `else`, declare it in the return union, or configure `with failure(#abortWave)`")
    .with_repair(
        RepairOption::single(
            insert_end,
            format!(" else ({joined}) -> #ok"),
            format!("handle unread push failure {joined} with `else`"),
        )
        .with_safety(RepairSafety::LocalControlOrFallback),
    );
    let bind_start = Span::new(
        check.push_span.file,
        check.push_span.start,
        check.push_span.start,
    );
    doc = doc.with_repair(
        RepairOption::single(bind_start, "ack = ", "bind push acknowledgment to `ack`")
            .with_safety(RepairSafety::LocalControlOrFallback),
    );
    Err(Box::new(doc))
}
