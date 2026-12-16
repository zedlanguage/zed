//! Linear `mustConsume(by:, else:)` and `onAbort` static checking, AST facet
//! extraction, and `E_UNCONSUMED_RESOURCE` diagnostic + closed repair synthesis
//! (`design/04-04 §4`, `design/05-06 §4.1`, `R5-01a/port-types`, `F-11`).

#![forbid(unsafe_code)]

mod facets;
mod unit_check;
mod unit_visit;
mod walk;

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_zir::validate::{
    ConsumeViolation, ConsumeViolationKind, MustConsumeSpec, validate_must_consume,
};
use zed_zir::{ValueId, ZirModule};

pub(crate) use self::facets::extract_port_spec_from_facets;
pub(crate) use self::unit_check::{check_unit_ports, collect_unit_must_consume_decls};
pub(crate) use self::walk::{collect_pat_binders, must_consume_site_tag, unwrap_facet_chain};

/// Permanent diagnostic code for unconsumed, aliased, or improperly consumed
/// linear `mustConsume` resources (`design/05-06 §4.1`).
pub const E_UNCONSUMED_RESOURCE: &str = "E_UNCONSUMED_RESOURCE";

/// Static surface declaration of a linear `mustConsume(by:, else:)` resource
/// facet with optional Step-2 `with onAbort(fn)` teardown.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MustConsumeDecl {
    /// Resource tag carried in [`zed_zir::ZirType::State`].
    pub resource_tag: SymId,
    /// Closed non-empty list of authorized normal consumer function symbols (`by: [f1, ..., fk]`).
    pub consumers: Vec<SymId>,
    /// Author's exact `else:` remediation text surfaced in `E_UNCONSUMED_RESOURCE`.
    pub else_msg: String,
    /// Optional Step-2 abnormal stop-release handler (`with onAbort(fn)`).
    pub on_abort: Option<SymId>,
    /// Source span of the resource type/facet declaration.
    pub decl_span: Span,
}

impl MustConsumeDecl {
    /// Converts this checker declaration into a ZIR [`MustConsumeSpec`].
    #[must_use]
    pub fn to_zir_spec(&self) -> MustConsumeSpec {
        MustConsumeSpec {
            resource_tag: self.resource_tag,
            consumers: self.consumers.clone(),
            else_msg: self.else_msg.clone(),
            on_abort: self.on_abort,
        }
    }
}

/// Iteratively extracts `with mustConsume(by:, else:)` and optional
/// `with onAbort(fn)` facets from a parsed `Expr::WithFacet` chain.
pub fn parse_must_consume_facet(
    arena: &AstArena,
    root: ExprId,
    resource_tag: SymId,
    interner: &Interner,
) -> Result<Option<MustConsumeDecl>, Box<DiagDoc>> {
    let mut cur = root;
    let mut consumers: Option<Vec<SymId>> = None;
    let mut else_msg: Option<String> = None;
    let mut on_abort: Option<(SymId, Span)> = None;
    let mut facet_span: Option<Span> = None;

    while let Some(Expr::WithFacet { base, facet, args }) = arena.expr(cur) {
        let span = arena.expr_span(cur).unwrap_or_else(Span::synthetic);
        match interner.resolve(*facet).unwrap_or("") {
            "mustConsume" => {
                if consumers.is_some() {
                    return Err(mc_err(
                        span,
                        "duplicate `with mustConsume(...)` facet on the same resource",
                    ));
                }
                facet_span = Some(span);
                let (by_list, msg) = extract_must_consume_args(arena, args, span, interner)?;
                consumers = Some(by_list);
                else_msg = Some(msg);
            }
            "onAbort" => {
                if on_abort.is_some() {
                    return Err(mc_err(
                        span,
                        "duplicate `with onAbort(...)` facet on the same resource",
                    ));
                }
                on_abort = Some((extract_on_abort_arg(arena, args, span)?, span));
            }
            _ => {}
        }
        cur = *base;
    }

    match (consumers, else_msg, facet_span) {
        (Some(by_list), Some(msg), Some(span)) => Ok(Some(MustConsumeDecl {
            resource_tag,
            consumers: by_list,
            else_msg: msg,
            on_abort: on_abort.map(|(sym, _)| sym),
            decl_span: span,
        })),
        _ => match on_abort {
            Some((_, abort_span)) => Err(Box::new(
                DiagDoc::error(
                    E_UNCONSUMED_RESOURCE,
                    abort_span,
                    "`with onAbort(fn)` requires a paired `with mustConsume(by:, else:)` facet",
                )
                .with_note(
                    "`onAbort` handles Step-2 abnormal stop-release only and pairs strictly with `mustConsume`",
                ),
            )),
            None => Ok(None),
        },
    }
}

fn mc_err(span: Span, msg: &'static str) -> Box<DiagDoc> {
    Box::new(DiagDoc::error(E_UNCONSUMED_RESOURCE, span, msg))
}

fn extract_must_consume_args(
    arena: &AstArena,
    args: &[CallArg],
    span: Span,
    interner: &Interner,
) -> Result<(Vec<SymId>, String), Box<DiagDoc>> {
    let mut by_list: Option<Vec<SymId>> = None;
    let mut else_msg: Option<String> = None;
    for arg in args {
        let label = arg.label.and_then(|s| interner.resolve(s)).unwrap_or("");
        let val_id = arg.value.ok_or_else(|| {
            mc_err(
                arg.span,
                "`mustConsume` facet argument requires an explicit value",
            )
        })?;
        match label {
            "by" => by_list = Some(parse_by_list(arena, val_id, arg.span, span)?),
            "else" => else_msg = Some(parse_else_msg(arena, val_id, arg.span, interner)?),
            _ => {}
        }
    }
    match (by_list, else_msg) {
        (Some(by), Some(msg)) => Ok((by, msg)),
        (None, _) => Err(mc_err(
            span,
            "`mustConsume` requires `by: [f1, ..., fk]` consumer list",
        )),
        (_, None) => Err(mc_err(
            span,
            "`mustConsume` requires `else: \"...\"` remediation message",
        )),
    }
}

fn parse_by_list(
    arena: &AstArena,
    val_id: ExprId,
    arg_span: Span,
    facet_span: Span,
) -> Result<Vec<SymId>, Box<DiagDoc>> {
    let Some(Expr::Array(elems)) = arena.expr(val_id) else {
        return Err(mc_err(
            arg_span,
            "`mustConsume(by: ...)` requires a closed consumer list `[f1, ..., fk]`",
        ));
    };
    let mut list = Vec::with_capacity(elems.len());
    for &elem in elems {
        let Some(Expr::Name(sym)) = arena.expr(elem) else {
            return Err(mc_err(
                arena.expr_span(elem).unwrap_or(facet_span),
                "`mustConsume(by: [...])` entries must be consumer function names",
            ));
        };
        list.push(*sym);
    }
    if list.is_empty() {
        return Err(mc_err(
            arg_span,
            "`mustConsume(by: [])` must list at least one consumer function",
        ));
    }
    Ok(list)
}

fn parse_else_msg(
    arena: &AstArena,
    val_id: ExprId,
    arg_span: Span,
    interner: &Interner,
) -> Result<String, Box<DiagDoc>> {
    let Some(Expr::String(raw_sym)) = arena.expr(val_id) else {
        return Err(mc_err(
            arg_span,
            "`mustConsume(..., else: ...)` requires a string literal message",
        ));
    };
    let raw = interner.resolve(*raw_sym).unwrap_or("");
    let unquoted = raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(raw)
        .to_owned();
    if unquoted.trim().is_empty() {
        return Err(mc_err(
            arg_span,
            "`mustConsume(..., else: \"\")` message must not be empty",
        ));
    }
    Ok(unquoted)
}

fn extract_on_abort_arg(
    arena: &AstArena,
    args: &[CallArg],
    span: Span,
) -> Result<SymId, Box<DiagDoc>> {
    if args.len() != 1 {
        return Err(mc_err(
            span,
            "`with onAbort(fn)` expects exactly one abort-handler function name",
        ));
    }
    let val_id = args[0].value.ok_or_else(|| {
        mc_err(
            args[0].span,
            "`with onAbort(fn)` requires an explicit function identifier",
        )
    })?;
    let Some(Expr::Name(sym)) = arena.expr(val_id) else {
        return Err(mc_err(
            arena.expr_span(val_id).unwrap_or(span),
            "`with onAbort(fn)` argument must be a function name",
        ));
    };
    Ok(*sym)
}

/// Verifies linear `mustConsume(by:, else:)` and `onAbort` rules over `module`
/// in `O(V + E)` and converts every violation into a structured
/// `E_UNCONSUMED_RESOURCE` [`DiagDoc`] carrying the author's exact `else:`
/// message and closed verified [`RepairOption`]s pointing at `f1..fk`.
#[must_use]
pub fn check_zir_must_consume<F>(
    module: &ZirModule,
    decls: &[MustConsumeDecl],
    interner: &Interner,
    source: Option<&str>,
    binding_name: F,
) -> Vec<DiagDoc>
where
    F: Fn(ValueId) -> Option<&'static str>,
{
    let specs: Vec<MustConsumeSpec> = decls.iter().map(MustConsumeDecl::to_zir_spec).collect();
    let Err(violations) = validate_must_consume(module, &specs) else {
        return Vec::new();
    };
    violations
        .iter()
        .map(|v| violation_to_diag(module, decls, v, interner, source, &binding_name))
        .collect()
}

fn violation_headline(tag_name: &str, v: &ConsumeViolation, interner: &Interner) -> String {
    match v.kind {
        ConsumeViolationKind::EmptyConsumerSet => {
            format!("`mustConsume` contract for `{tag_name}` lists no authorized consumers")
        }
        ConsumeViolationKind::UnconsumedAtExit => {
            format!("unconsumed `{tag_name}` resource: {}", v.else_msg)
        }
        ConsumeViolationKind::DoubleConsumed => {
            format!(
                "`{tag_name}` resource consumed more than once: {}",
                v.else_msg
            )
        }
        ConsumeViolationKind::UnauthorizedConsumer {
            called,
            is_on_abort: true,
        } => {
            let cname = interner.resolve(called).unwrap_or("onAbort");
            format!(
                "`onAbort` handler `{cname}` cannot satisfy normal `mustConsume` for `{tag_name}`: {}",
                v.else_msg
            )
        }
        ConsumeViolationKind::UnauthorizedConsumer {
            called,
            is_on_abort: false,
        } => {
            let cname = interner.resolve(called).unwrap_or("<indirect>");
            format!(
                "`{cname}` is not an authorized `mustConsume` consumer for `{tag_name}`: {}",
                v.else_msg
            )
        }
        ConsumeViolationKind::CapturedByLambda => {
            format!(
                "linear `{tag_name}` resource cannot be captured by a closure: {}",
                v.else_msg
            )
        }
        ConsumeViolationKind::LeakedInLoop => {
            format!(
                "outer linear `{tag_name}` resource cannot be consumed inside a loop: {}",
                v.else_msg
            )
        }
        ConsumeViolationKind::BranchConsumptionMismatch => {
            format!(
                "branches disagree on consuming linear `{tag_name}` resource: {}",
                v.else_msg
            )
        }
        ConsumeViolationKind::PackedIntoPrimitive => {
            format!(
                "linear `{tag_name}` resource cannot be packed into a non-consumer primitive: {}",
                v.else_msg
            )
        }
    }
}

fn violation_to_diag<F>(
    module: &ZirModule,
    decls: &[MustConsumeDecl],
    v: &ConsumeViolation,
    interner: &Interner,
    source: Option<&str>,
    binding_name: &F,
) -> DiagDoc
where
    F: Fn(ValueId) -> Option<&'static str>,
{
    let tag_name = interner.resolve(v.resource_tag).unwrap_or("resource");
    let decl_span = decls
        .iter()
        .find(|d| d.resource_tag == v.resource_tag)
        .map_or_else(Span::synthetic, |d| d.decl_span);
    let span = module.node_span(v.node).unwrap_or(decl_span);
    let mut doc = DiagDoc::error(
        E_UNCONSUMED_RESOURCE,
        span,
        violation_headline(tag_name, v, interner),
    );
    if !v.else_msg.is_empty() {
        doc = doc.with_note(v.else_msg.clone());
    }
    if v.has_on_abort {
        doc = doc.with_note(
            "`with onAbort(fn)` runs strictly during abnormal Step-2 stop-release unwinding and never satisfies normal exit",
        );
    }
    doc = doc.with_secondary_label(
        decl_span,
        format!("`{tag_name}` declared `mustConsume` here"),
    );
    let bind = binding_name(v.value).unwrap_or("resource");
    let insert_span = Span::new(span.file, span.end, span.end);
    for &consumer_sym in &v.consumers {
        let cname = interner.resolve(consumer_sym).unwrap_or("consume");
        let opt = RepairOption::single(
            insert_span,
            format!("; {cname}({bind})"),
            format!("consume `{bind}` with `{cname}({bind})`"),
        )
        .with_safety(RepairSafety::LocalControlOrFallback);
        if crate::repairs::verify_repair(&opt, source, span) {
            doc = doc.with_repair(opt);
        }
    }
    doc
}
