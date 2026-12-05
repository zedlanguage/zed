//! Direct external-effect classification unified with [`crate::ports`] and
//! [`crate::ports_consume::extract_port_spec_from_facets`] (`design/03-06 §6.1`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_resolve::{DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{Annot, AstArena, Expr, ExprId, PushTarget, Type, TypeId as AstTypeId};
use zed_types::TypeNode;

use crate::ports::PortDirection;
use crate::ports_consume::extract_port_spec_from_facets;

use super::ExternalEffects;
use super::graph::GraphBuild;

/// Canonical built-in void external write-sink names shared by external-effect
/// inference (`effects::direct`) and Form 0 statement-only classification
/// (`block_check::{analyze, prepass}`).
pub(crate) fn is_builtin_write_sink_name(name: &str) -> bool {
    matches!(
        name,
        "print"
            | "println"
            | "eprint"
            | "eprintln"
            | "write"
            | "flush"
            | "close"
            | "writeFile"
            | "deleteFile"
            | "removeFile"
            | "mkdir"
            | "rmdir"
            | "renameFile"
            | "storeWrite"
            | "storeDelete"
            | "storeCommit"
            | "storeRollback"
            | "commit"
            | "rollback"
    )
}

/// Classifies an AST type annotation as either an external port struct
/// (`Some(true)`, e.g. `MainArgs`, `Files`, `Socket`) or a pure non-port
/// type/record (`Some(false)`, e.g. user `struct Cfg`).
pub(super) fn classify_ast_type_is_port_struct(
    ast: &AstArena,
    ty_id: AstTypeId,
    interner: &Interner,
) -> Option<bool> {
    match ast.ty(ty_id)? {
        Type::Name(path) | Type::Apply { path, .. } => {
            let last = path.last().and_then(|&s| interner.resolve(s))?;
            Some(is_external_port_struct_name(last))
        }
        Type::Record { .. } => Some(false),
        _ => None,
    }
}

fn is_external_port_struct_name(name: &str) -> bool {
    matches!(
        name,
        "MainArgs"
            | "Files"
            | "Socket"
            | "Env"
            | "Stdio"
            | "Process"
            | "Clock"
            | "Random"
            | "Store"
            | "Http"
    )
}

/// Classifies direct effects of a `@foreign` callable declaration's annotations.
///
/// A `@foreign` declaration carries `READ_WRITE` unless explicitly annotated
/// `@pure` or `@foreign(pure: true)`.
pub(super) fn foreign_annot_effects(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
) -> ExternalEffects {
    let mut is_foreign = false;
    let mut is_pure = false;
    for annot in annots {
        match interner.resolve(annot.name) {
            Some("foreign") => {
                is_foreign = true;
                for arg in &annot.args {
                    if arg.label.and_then(|s| interner.resolve(s)) == Some("pure")
                        && arg
                            .value
                            .is_some_and(|v| matches!(ast.expr(v), Some(Expr::Bool(true))))
                    {
                        is_pure = true;
                    }
                }
            }
            Some("pure") => is_pure = true,
            _ => {}
        }
    }
    if is_foreign && !is_pure {
        ExternalEffects::READ_WRITE
    } else {
        ExternalEffects::PURE
    }
}

/// Extracts declared [`PortDirection`] from an `Expr::WithFacet` chain using
/// the shared [`extract_port_spec_from_facets`] parser plus `with store(...)`.
pub(super) fn extract_bound_port_direction(
    ast: &AstArena,
    root: ExprId,
    name: SymId,
    interner: &Interner,
) -> Option<PortDirection> {
    if let Some((spec, _)) = extract_port_spec_from_facets(ast, root, name, interner) {
        return Some(spec.direction);
    }
    let mut cur = root;
    while let Some(Expr::WithFacet { base, facet, .. }) = ast.expr(cur) {
        match interner.resolve(*facet) {
            Some("store") => return Some(PortDirection::Store),
            Some("inStream") => return Some(PortDirection::InStream),
            Some("pull") => return Some(PortDirection::Pull),
            Some("outStream") => return Some(PortDirection::OutStream),
            _ => {}
        }
        cur = *base;
    }
    None
}

/// Returns `true` when a `Stmt::Push` target is a primed loop-generation state
/// push (`x'[i] <- v;`) rather than an external output port push.
pub(super) fn is_primed_loop_push(target: &PushTarget, interner: &Interner) -> bool {
    target.port.is_none()
        && target.path.len() == 1
        && target
            .path
            .first()
            .and_then(|&s| interner.resolve(s))
            .is_some_and(|name| name.ends_with('\''))
}

/// Returns `true` when `name` is a pure higher-order collection/combinator
/// function or method whose call site inherits the effect summary of supplied
/// callable arguments (`design/03-06 §6.1`).
pub(super) fn is_pure_hof_combinator(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "where"
            | "filter"
            | "fold"
            | "foldl"
            | "foldr"
            | "reduce"
            | "scan"
            | "flatMap"
            | "forEach"
            | "each"
            | "any"
            | "all"
            | "find"
            | "count"
            | "sortBy"
            | "groupBy"
            | "keyBy"
            | "rekey"
            | "remap"
            | "discard"
            | "discardTopDown"
            | "classes"
            | "zipWith"
    )
}

/// Direct external effects of calling a prelude/unresolved built-in function.
pub(super) fn builtin_call_effects(name: &str) -> ExternalEffects {
    if is_builtin_write_sink_name(name) {
        return ExternalEffects::WRITES;
    }
    match name {
        "now" | "wallTime" | "systemZone" | "rand" | "random" | "randomBytes" | "clock"
        | "readFile" | "readDir" | "envVar" | "getEnv" | "storeRead" | "storeGet" => {
            ExternalEffects::READS
        }
        "spawn" | "run" | "connect" | "listen" => ExternalEffects::READ_WRITE,
        _ => ExternalEffects::PURE,
    }
}

/// Direct external effects of a `receiver.method(...)` call on a scoped port/store.
pub(super) fn direct_method_effects(
    gb: &GraphBuild<'_>,
    receiver: ExprId,
    method: SymId,
) -> ExternalEffects {
    let mname = gb.interner.resolve(method).unwrap_or("");
    if let Some(dir) = expr_port_direction(gb, receiver) {
        let is_write = matches!(
            mname,
            "set"
                | "put"
                | "insert"
                | "delete"
                | "remove"
                | "commit"
                | "rollback"
                | "write"
                | "push"
                | "send"
        );
        return ExternalEffects::from_port_direction(dir, is_write);
    }
    if is_builtin_or_unresolved_callee(gb.resolved, receiver)
        && let Some(Expr::Name(s)) = gb.ast.expr(receiver)
        && matches!(gb.interner.resolve(*s), Some("store" | "db" | "fs"))
    {
        if matches!(
            mname,
            "commit" | "rollback" | "storeWrite" | "storeDelete" | "write"
        ) {
            return ExternalEffects::WRITES;
        }
        if matches!(mname, "read" | "get" | "load" | "storeRead") {
            return ExternalEffects::READS;
        }
    }
    ExternalEffects::PURE
}

/// Direct external read effects of a field access (`m.stdin`, `m.env`, `m.signals`,
/// `p.stdout`, etc.) preserving `MainArgs` / port structs as `READS` while keeping
/// user-defined non-port structs (`Cfg`) `PURE` across both `check_unit` and
/// standalone `analyze_unit_effects`.
pub(super) fn direct_field_read_effects(
    gb: &GraphBuild<'_>,
    receiver: ExprId,
    field: SymId,
) -> ExternalEffects {
    if let Some(dir) = expr_port_direction(gb, receiver) {
        return ExternalEffects::from_port_direction(dir, false);
    }
    let fname = gb.interner.resolve(field).unwrap_or("");
    if !matches!(
        fname,
        "stdin" | "env" | "signals" | "args" | "files" | "dir"
    ) {
        return ExternalEffects::PURE;
    }
    if let Some(Resolution::Single(def_id)) = gb.resolved.expr_resolution(receiver) {
        if gb.port_struct_defs.contains(def_id) {
            return ExternalEffects::READS;
        }
        if gb.pure_struct_defs.contains(def_id) {
            return ExternalEffects::PURE;
        }
    }
    if matches!(gb.ast.expr(receiver), Some(Expr::Record(_))) {
        return ExternalEffects::PURE;
    }
    if let Some(rty) = gb.env.expr_types.get(receiver.0).copied()
        && matches!(gb.env.arena.get(rty), Some(TypeNode::Record(_)))
    {
        return ExternalEffects::PURE;
    }
    ExternalEffects::READS
}

/// Direct external read effects of a facet read (`main::files`, `main::args`,
/// `fs::dir`, `fs::bytes`, etc.).
pub(super) fn direct_facet_read_effects(
    gb: &GraphBuild<'_>,
    receiver: ExprId,
    facet: SymId,
) -> ExternalEffects {
    if let Some(dir) = expr_port_direction(gb, receiver) {
        return ExternalEffects::from_port_direction(dir, false);
    }
    let fname = gb.interner.resolve(facet).unwrap_or("");
    if !matches!(fname, "files" | "dir" | "args" | "bytes" | "env" | "stdin") {
        return ExternalEffects::PURE;
    }
    if is_external_root_receiver(gb, receiver) {
        return ExternalEffects::READS;
    }
    ExternalEffects::PURE
}

/// Direct external read effects of reading a scoped bound port or indexing a port/store.
pub(super) fn direct_name_or_index_read_effects(
    gb: &GraphBuild<'_>,
    expr_id: ExprId,
) -> ExternalEffects {
    match gb.ast.expr(expr_id) {
        Some(Expr::Name(_)) => expr_port_direction(gb, expr_id)
            .filter(|d| !matches!(d, PortDirection::OutStream))
            .map_or(ExternalEffects::PURE, |d| {
                ExternalEffects::from_port_direction(d, false)
            }),
        Some(Expr::Index { receiver, .. }) => {
            if let Some(dir) = expr_port_direction(gb, *receiver)
                && !matches!(dir, PortDirection::OutStream)
            {
                return ExternalEffects::from_port_direction(dir, false);
            }
            if is_builtin_or_unresolved_callee(gb.resolved, *receiver)
                && let Some(Expr::Name(sym)) = gb.ast.expr(*receiver)
                && matches!(gb.interner.resolve(*sym), Some("fs" | "store" | "env"))
            {
                return ExternalEffects::READS;
            }
            ExternalEffects::PURE
        }
        _ => ExternalEffects::PURE,
    }
}

/// Returns `true` when `callee_expr` resolves to a prelude or unresolved name
/// (not shadowed by a user-defined function or local binding).
pub(crate) fn is_builtin_or_unresolved_callee(
    resolved: &ResolvedUnit,
    callee_expr: ExprId,
) -> bool {
    match resolved.expr_resolution(callee_expr) {
        None | Some(Resolution::Error) => true,
        Some(Resolution::Single(def_id)) => resolved
            .def(*def_id)
            .is_some_and(|d| matches!(d.kind, DefKind::Prelude { .. })),
        _ => false,
    }
}

fn expr_port_direction(gb: &GraphBuild<'_>, eid: ExprId) -> Option<PortDirection> {
    if let Some(Resolution::Single(def_id)) = gb.resolved.expr_resolution(eid) {
        return gb.port_dirs.get(def_id).copied();
    }
    None
}

fn is_external_root_receiver(gb: &GraphBuild<'_>, mut receiver: ExprId) -> bool {
    loop {
        if let Some(Resolution::Single(def_id)) = gb.resolved.expr_resolution(receiver) {
            if gb.port_struct_defs.contains(def_id) {
                return true;
            }
            if gb.pure_struct_defs.contains(def_id) {
                return false;
            }
        }
        match gb.ast.expr(receiver) {
            Some(Expr::Name(sym)) => {
                return is_builtin_or_unresolved_callee(gb.resolved, receiver)
                    && matches!(
                        gb.interner.resolve(*sym),
                        Some("main" | "fs" | "m" | "store")
                    );
            }
            Some(
                Expr::ReadFacet {
                    receiver: inner, ..
                }
                | Expr::Field {
                    receiver: inner, ..
                },
            ) => receiver = *inner,
            _ => return false,
        }
    }
}
