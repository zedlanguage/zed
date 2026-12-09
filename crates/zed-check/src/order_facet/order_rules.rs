//! Ordering-preservation level facet (`order(...)`) typing, join-conflict
//! rejection, `without order(...)` validation, and equality-invariance rules
//! (`design/04-04 §2.1, §2.3.5, §2.5(5) & §5`, `design/03-06 §6.1 & §6.6`).
//!
//! Directly layers atop [`crate::order::SeqOrderFact`] with zero lattice duplication.

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, Type as AstType, TypeId as AstTypeId};
use zed_types::{FacetArg, FacetKind, FacetRegistry, FacetSet};

use crate::facet::apply_without_checked;
use crate::order::{
    Monotonicity, OrderKeyId, OrderRelation, SeqOrderFact, propagate_monotone_order,
};

use super::{E_ORDER_INVALID_WITHOUT, E_ORDER_JOIN_CONFLICT};

/// Output-port stream ordering mode (`design/03-06 §6.1 & §6.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortOrderMode {
    /// Deterministic keypath output ordering (default on `Stream` outputs).
    Keypath,
    /// Relaxed per-wave interleaving (`with order(#wave)`).
    Wave,
    /// Relaxed arrival-order interleaving (`with order(#arrival)`).
    Arrival,
}

impl PortOrderMode {
    /// Canonical surface atom label.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Keypath => "#keypath",
            Self::Wave => "#wave",
            Self::Arrival => "#arrival",
        }
    }

    const fn hash_tag(self) -> u8 {
        match self {
            Self::Keypath => 1,
            Self::Wave => 2,
            Self::Arrival => 3,
        }
    }
}

/// Level-order facet attached to a collection type/value or output port
/// (`design/04-04 §5`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum OrderLevelFacet {
    /// No explicit `order(...)` facet attached.
    #[default]
    Unordered,
    /// Sequence/collection total key order backed by [`SeqOrderFact`].
    Sequence(SeqOrderFact),
    /// Named declarative collection level ordering (e.g., `order(#insertion)`).
    Named(String),
    /// Output port ordering policy (`#keypath`, `#wave`, `#arrival`).
    PortMode(PortOrderMode),
}

impl OrderLevelFacet {
    /// Returns `true` iff no order facet is attached (or sequence order is `Unknown`).
    #[must_use]
    pub fn is_unordered(&self) -> bool {
        matches!(
            self,
            Self::Unordered | Self::Sequence(SeqOrderFact::Unknown)
        )
    }

    /// Returns a canonical human-readable spelling for diagnostics and `without` matching.
    #[must_use]
    pub fn canonical_label(&self) -> String {
        match self {
            Self::Unordered | Self::Sequence(SeqOrderFact::Unknown) => "#unordered".to_owned(),
            Self::Sequence(SeqOrderFact::Trivial) => "#trivial".to_owned(),
            Self::Sequence(SeqOrderFact::Ordered(rel)) => {
                let prefix = if rel.strict { "strict_" } else { "" };
                format!("#{prefix}{}:{}", rel.dir.as_str(), rel.key_id.canonical)
            }
            Self::Named(n) => format!("#{n}"),
            Self::PortMode(m) => m.as_str().to_owned(),
        }
    }

    /// Writes a canonical interner-independent representation into `h`.
    pub fn write_hash(&self, h: &mut Hasher) {
        match self {
            Self::Unordered | Self::Sequence(SeqOrderFact::Unknown) => h.write_tag(0),
            Self::Sequence(fact) => {
                h.write_tag(1);
                h.write_digest(fact.digest());
            }
            Self::Named(name) => {
                h.write_tag(2);
                h.write_str(name);
            }
            Self::PortMode(mode) => {
                h.write_tag(3);
                h.write_tag(mode.hash_tag());
            }
        }
    }

    /// Transfer rule for subsequence-preserving operations (`where`, `filter`,
    /// `discard`, `take`, `drop`, `slice`, `sliceByKey`).
    #[must_use]
    pub fn preserve_subsequence(&self) -> Self {
        match self {
            Self::Sequence(f) => Self::Sequence(f.preserve_subsequence()),
            other => other.clone(),
        }
    }

    /// Transfer rule for sequence reversal (`reverse` / `rev`).
    #[must_use]
    pub fn preserve_reverse(&self) -> Self {
        match self {
            Self::Sequence(f) => Self::Sequence(f.reverse()),
            Self::Named(_) => Self::Unordered,
            other => other.clone(),
        }
    }

    /// Transfer rule for element-wise `.map` given the lambda's [`Monotonicity`].
    #[must_use]
    pub fn preserve_map(&self, mono: Monotonicity) -> Self {
        match self {
            Self::Sequence(f) => Self::Sequence(propagate_monotone_order(f, mono)),
            Self::Named(n) => match mono {
                Monotonicity::StrictIncreasing
                | Monotonicity::WeakIncreasing
                | Monotonicity::Constant => Self::Named(n.clone()),
                Monotonicity::StrictDecreasing
                | Monotonicity::WeakDecreasing
                | Monotonicity::NonMonotone => Self::Unordered,
            },
            other => other.clone(),
        }
    }

    /// Joins orders across live control-flow branches (`if` / `match` / `else`),
    /// preserving shared order and degrading mismatched branches to `Unordered`.
    #[must_use]
    pub fn join_branch(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Sequence(SeqOrderFact::Trivial), x)
            | (x, Self::Sequence(SeqOrderFact::Trivial)) => x.clone(),
            (Self::Sequence(a), Self::Sequence(b)) => {
                let j = a.join(b);
                if j.is_unknown() {
                    Self::Unordered
                } else {
                    Self::Sequence(j)
                }
            }
            (Self::Named(a), Self::Named(b)) if a == b => Self::Named(a.clone()),
            (Self::PortMode(a), Self::PortMode(b)) if a == b => Self::PortMode(*a),
            _ => Self::Unordered,
        }
    }
}

/// Normative predicate (`design/04-04 §2.1 & §5`): `order(...)` ALWAYS participates in typing.
#[must_use]
pub const fn order_participates_in_typing() -> bool {
    true
}

/// Normative predicate (`design/04-04 §2.1 & §5`): `order(...)` NEVER participates
/// in value equality (`==` and `!=` ignore collection order).
#[must_use]
pub const fn order_participates_in_value_equality() -> bool {
    FacetKind::Semantic.enters_value_equality(true)
}

/// Verifies order compatibility on a collection join (`join`, `joinN`, `zip`,
/// `zipN`, `merge`, `intervalJoin`) (`design/04-04 §5`).
///
/// Identical or trivially ordered inputs preserve order; conflicting explicit
/// orders are rejected with `E_ORDER_JOIN_CONFLICT` and actionable repair options.
pub fn check_order_join(
    lhs: &OrderLevelFacet,
    rhs: &OrderLevelFacet,
    span: Span,
) -> Result<OrderLevelFacet, Box<DiagDoc>> {
    if lhs.is_unordered() && rhs.is_unordered() {
        return Ok(OrderLevelFacet::Unordered);
    }
    match (lhs, rhs) {
        (OrderLevelFacet::Sequence(SeqOrderFact::Trivial), x)
        | (x, OrderLevelFacet::Sequence(SeqOrderFact::Trivial)) => Ok(x.clone()),
        (OrderLevelFacet::Sequence(a), OrderLevelFacet::Sequence(b)) => {
            let joined = a.join(b);
            if !joined.is_unknown() {
                return Ok(OrderLevelFacet::Sequence(joined));
            }
            Err(order_conflict_diag(lhs, rhs, span))
        }
        (OrderLevelFacet::Named(a), OrderLevelFacet::Named(b)) if a == b => {
            Ok(OrderLevelFacet::Named(a.clone()))
        }
        (OrderLevelFacet::PortMode(a), OrderLevelFacet::PortMode(b)) if a == b => {
            Ok(OrderLevelFacet::PortMode(*a))
        }
        _ => Err(order_conflict_diag(lhs, rhs, span)),
    }
}

fn order_conflict_diag(lhs: &OrderLevelFacet, rhs: &OrderLevelFacet, span: Span) -> Box<DiagDoc> {
    let l = lhs.canonical_label();
    let r = rhs.canonical_label();
    let insert = Span::new(span.file, span.end, span.end);
    Box::new(
        DiagDoc::error(
            E_ORDER_JOIN_CONFLICT,
            span,
            format!(
                "conflicting collection `order(...)` facets on join: left carries `order({l})`, right carries `order({r})`"
            ),
        )
        .with_note("reconcile collection orders explicitly via `.sortBy(...)` or strip an explicit order with `without order(...)`")
        .with_repair(
            RepairOption::single(
                insert,
                format!(" without order({r})"),
                format!("drop conflicting `order({r})` explicitly before joining"),
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        ),
    )
}

/// Validates `x without order(requested)` through the canonical prelude
/// [`FacetRegistry`] (`design/04-04 §2.3.5`: `order` sets `removable: true`,
/// must match the exact carried argument, and is forbidden on types).
pub fn check_order_without(
    current: &OrderLevelFacet,
    requested: &OrderLevelFacet,
    on_type: bool,
    span: Span,
) -> Result<OrderLevelFacet, Box<DiagDoc>> {
    let reg = FacetRegistry::with_prelude();
    let mut set = FacetSet::new();
    let Some(order_id) = reg.id_by_name("order") else {
        return Ok(OrderLevelFacet::Unordered);
    };
    if !current.is_unordered() {
        let cur_arg = FacetArg::Atom(current.canonical_label().trim_start_matches('#').to_owned());
        let att = zed_types::FacetAttachment {
            facet_id: order_id,
            arg: cur_arg,
            origin: zed_types::FacetOrigin::Written,
            site: None,
        };
        let _ = set.attach(&reg, att, None);
    }
    let req_arg = FacetArg::Atom(
        requested
            .canonical_label()
            .trim_start_matches('#')
            .to_owned(),
    );
    apply_without_checked(&reg, &mut set, order_id, &req_arg, on_type, span).map_err(|err| {
        Box::new(
            DiagDoc::error(
                E_ORDER_INVALID_WITHOUT,
                span,
                format!(
                    "invalid `without order({})`: {}",
                    requested.canonical_label(),
                    err.headline
                ),
            )
            .with_note(format!(
                "value currently carries `order({})`; `without` requires exact argument match and applies only to value expressions",
                current.canonical_label()
            )),
        )
    })?;
    Ok(OrderLevelFacet::Unordered)
}

/// Parses arguments of `with order(...)` or `@order(...)` into [`OrderLevelFacet`].
#[must_use]
pub(super) fn parse_order_facet_args(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
) -> Option<OrderLevelFacet> {
    if args.len() != 1 {
        return None;
    }
    let first = args.first()?.value?;
    let (raw, is_string) = match ast.expr(first) {
        Some(Expr::Atom(s) | Expr::Name(s)) => (interner.resolve(*s)?, false),
        Some(Expr::String(s)) => (interner.resolve(*s)?.trim_matches('"'), true),
        _ => return None,
    };
    let key = raw.trim_start_matches('#');
    match key {
        "asc" => Some(OrderLevelFacet::Sequence(SeqOrderFact::Ordered(
            OrderRelation::stable_asc(OrderKeyId::identity()),
        ))),
        "desc" => Some(OrderLevelFacet::Sequence(SeqOrderFact::Ordered(
            OrderRelation::stable_desc(OrderKeyId::identity()),
        ))),
        "strictAsc" => Some(OrderLevelFacet::Sequence(SeqOrderFact::Ordered(
            OrderRelation::strict_asc(OrderKeyId::identity()),
        ))),
        "strictDesc" => Some(OrderLevelFacet::Sequence(SeqOrderFact::Ordered(
            OrderRelation::strict_desc(OrderKeyId::identity()),
        ))),
        "keypath" => Some(OrderLevelFacet::PortMode(PortOrderMode::Keypath)),
        "wave" => Some(OrderLevelFacet::PortMode(PortOrderMode::Wave)),
        "arrival" => Some(OrderLevelFacet::PortMode(PortOrderMode::Arrival)),
        "unordered" => Some(OrderLevelFacet::Unordered),
        "insertion" | "declared" => Some(OrderLevelFacet::Named(key.to_owned())),
        other if is_string && !other.is_empty() => Some(OrderLevelFacet::Named(other.to_owned())),
        _ => None,
    }
}

/// Audits every `with order(...)` type/value facet and `@order(...)` annotation
/// in `ast`, rejecting unknown order atoms or malformed arguments (`O(|AST|)`).
pub(super) fn validate_order_facet_args(
    ast: &AstArena,
    interner: &Interner,
    diags: &mut Vec<DiagDoc>,
) {
    let mut check = |facet: zed_intern::SymId, args: &[CallArg], span: Span| {
        if interner.resolve(facet) != Some("order") || args.is_empty() {
            return;
        }
        if parse_order_facet_args(ast, args, interner).is_none() {
            diags.push(DiagDoc::error(
                crate::facet::E_FACET_ARG_INVALID,
                span,
                "invalid `order(...)` facet argument: expected `#asc`, `#desc`, `#strictAsc`, \
                 `#strictDesc`, `#keypath`, `#wave`, `#arrival`, `#unordered`, `#insertion`, \
                 `#declared`, or a named order string (`design/04-04 §5`)",
            ));
        }
    };
    for raw in 0..ast.type_count() {
        let tid = AstTypeId(u32::try_from(raw).unwrap_or(u32::MAX));
        for f in ast.type_facets(tid).unwrap_or_default() {
            check(f.facet, &f.args, f.span);
        }
    }
    for raw in 0..ast.expr_count() {
        let eid = zed_syntax::ast::ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Expr::WithFacet { facet, args, .. }) = ast.expr(eid) {
            let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            check(*facet, args, span);
        }
    }
    for raw in 0..ast.decl_count() {
        let did = zed_syntax::ast::DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(zed_syntax::ast::Decl::Annotated { annots, .. }) = ast.decl(did) {
            for a in annots {
                check(a.name, &a.args, a.span);
            }
        }
    }
}

/// Iteratively extracts an explicit `with order(...)` facet from an AST type.
#[must_use]
pub(super) fn extract_ast_type_order(
    ast: &AstArena,
    root: AstTypeId,
    interner: &Interner,
) -> OrderLevelFacet {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if let Some(facets) = ast.type_facets(tid) {
            for f in facets {
                if interner.resolve(f.facet) == Some("order")
                    && let Some(ord) = parse_order_facet_args(ast, &f.args, interner)
                {
                    return ord;
                }
            }
        }
        if let Some(AstType::Array(inner) | AstType::Range { base: inner, .. }) = ast.ty(tid) {
            stack.push(*inner);
        }
    }
    OrderLevelFacet::Unordered
}

/// Returns `true` for collection-join built-in function/method names enforcing
/// order compatibility (`design/04-04 §5`).
#[must_use]
pub(super) fn is_order_join_op(name: &str) -> bool {
    matches!(
        name,
        "join" | "join3" | "joinN" | "zip" | "zipN" | "merge" | "intervalJoin"
    )
}
