//! Direct external-effect classification unified with [`crate::ports`] and
//! [`crate::ports_consume::extract_port_spec_from_facets`] (`design/03-06 §6.1`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_resolve::{DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, Expr, ExprId, PushTarget, Type, TypeId as AstTypeId};
use zed_types::{TypeArena, TypeId as CheckedTypeId, TypeNode};

use crate::ports::PortDirection;
use crate::ports_consume::extract_port_spec_from_facets;

use super::ExternalEffects;
use super::graph::GraphBuild;
use super::port_policy::{
    DirectEffectDetail, PortCommuteFacet, is_clock_name, is_keypath_builtin_write_name,
};

/// Canonical built-in void statement-only external write-sink names used by
/// Form 0 block classification (`block_check::{sinks, prepass}`, `elab::block_elab`).
/// Excludes value-returning Phase-2 port operations (`writeFile`, `storeCommit`, `storeRollback`).
pub(crate) fn is_builtin_void_sink_name(name: &str) -> bool {
    matches!(
        name,
        "print"
            | "println"
            | "eprint"
            | "eprintln"
            | "write"
            | "flush"
            | "close"
            | "deleteFile"
            | "removeFile"
            | "mkdir"
            | "rmdir"
            | "renameFile"
            | "storeWrite"
            | "store_open"
            | "store_begin"
            | "store_put"
            | "store_delete"
            | "store_commit"
            | "store_rollback"
            | "store_checkpoint"
            | "store_migrate"
            | "store_close"
            | "commit"
            | "rollback"
    )
}

/// Canonical built-in external write-sink names shared by external-effect
/// inference (`effects::direct`) and `@erased` impurity checks.
pub(crate) fn is_builtin_write_sink_name(name: &str) -> bool {
    is_builtin_void_sink_name(name)
        || matches!(
            name,
            "writeFile"
                | "writeBytes"
                | "writeFileBytes"
                | "storeDelete"
                | "storeCommit"
                | "storeRollback"
                | "storePut"
                | "logWrite"
                | "netTcpSend"
                | "netTcpSendBytes"
                | "netUdpSendTo"
                | "netClose"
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
            | "Pmu"
    )
}

/// Extracts declared [`PortDirection`] from an `Expr::WithFacet` chain using
/// the shared [`extract_port_spec_from_facets`] parser plus `with store(...)`.
pub(super) fn extract_bound_port_direction(
    ast: &AstArena,
    root: ExprId,
    name: SymId,
    interner: &Interner,
) -> Option<PortDirection> {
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
    extract_port_spec_from_facets(ast, root, name, interner).map(|(spec, _)| spec.direction)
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

/// Direct external effects of calling a prelude/unresolved built-in function,
/// distinguishing `orderIndependentRead` vs `readsOrderDependentExternal` and
/// `#keypath` stream writes vs general external writes (`design/03-06 §6.1`).
pub(crate) fn builtin_call_effect_detail(name: &str) -> DirectEffectDetail {
    if is_builtin_write_sink_name(name) {
        return if is_keypath_builtin_write_name(name) {
            DirectEffectDetail::WRITES_KEYPATH
        } else {
            DirectEffectDetail::WRITES_NON_KEYPATH
        };
    }
    match name {
        "randomBytes" | "rand" | "random" | "osEntropy" | "envVar" | "getEnv" | "store_get"
        | "store_txn_get" => DirectEffectDetail::READS_ORDER_INDEP,
        "now" | "wallTime" | "clockNow" | "systemZone" | "clock" | "monoTime" | "instant"
        | "osMonotonicTime" | "readFile" | "readBytes" | "readFileBytes" | "fileExists"
        | "readDir" | "readLine" | "readStdinBytes" | "readPort" | "recv" | "storeRead"
        | "storeGet" | "storeGen" | "heap_alloc_bytes" | "heap_live_objects" => {
            DirectEffectDetail::READS_ORDER_DEP
        }
        "spawn" | "run" | "runProc" | "osSpawn" | "osWrite" | "sleep" | "writePort" | "send"
        | "connect" | "listen" | "netTcpListen" | "netTcpConnect" | "netTcpAccept"
        | "netTcpRecv" | "netTcpRecvBytes" | "netLocalAddr" | "netUdpBind" | "netUdpRecvFrom"
        | "storeNew" | "storeNewGen" | "storeBegin" | "policyTimeout" | "policyRetry"
        | "policyHedge" | "policyBreakerNew" | "policyBreakerCall" | "policyRateNew"
        | "policyRateAllow" | "policyBoundNew" | "policyBoundPush" | "policyBoundPop"
        | "pmu_open" | "pmu_start" | "pmu_stop_read" | "pmu_close" => {
            DirectEffectDetail::READ_WRITE
        }
        _ => DirectEffectDetail::PURE,
    }
}

/// Direct external effects of a `receiver.method(...)` call on a scoped port/store.
pub(super) fn direct_method_detail(
    gb: &GraphBuild<'_>,
    receiver: ExprId,
    method: SymId,
) -> DirectEffectDetail {
    let mname = gb.interner.resolve(method).unwrap_or("");
    if let Some((def_id, dir)) = expr_port_def_and_dir(gb, receiver) {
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
        return port_interaction_detail(gb, def_id, dir, is_write);
    }
    if is_builtin_or_unresolved_callee(gb.resolved, receiver)
        && let Some(Expr::Name(s)) = gb.ast.expr(receiver)
        && matches!(gb.interner.resolve(*s), Some("store" | "db" | "fs"))
    {
        if matches!(
            mname,
            "commit" | "rollback" | "storeWrite" | "storeDelete" | "write"
        ) {
            return DirectEffectDetail::WRITES_NON_KEYPATH;
        }
        if matches!(mname, "read" | "get" | "load" | "storeRead") {
            return DirectEffectDetail::READS_ORDER_DEP;
        }
    }
    DirectEffectDetail::PURE
}

/// Direct external read effects of a field access (`m.stdin`, `m.env`, `m.signals`,
/// `p.stdout`, etc.), classifying `args`/`env` as `orderIndependentRead` and
/// `stdin`/`signals`/`files`/`dir`/`clock` as `readsOrderDependentExternal`.
pub(super) fn direct_field_read_detail(
    gb: &GraphBuild<'_>,
    receiver: ExprId,
    field: SymId,
) -> DirectEffectDetail {
    if let Some((def_id, dir)) = expr_port_def_and_dir(gb, receiver) {
        return port_interaction_detail(gb, def_id, dir, false);
    }
    let fname = gb.interner.resolve(field).unwrap_or("");
    if !matches!(
        fname,
        "stdin" | "env" | "signals" | "args" | "files" | "dir" | "clock"
    ) {
        return DirectEffectDetail::PURE;
    }
    let detail = if matches!(fname, "args" | "env") {
        DirectEffectDetail::READS_ORDER_INDEP
    } else {
        DirectEffectDetail::READS_ORDER_DEP
    };
    if let Some(Resolution::Single(def_id)) = gb.resolved.expr_resolution(receiver) {
        if gb.port_struct_defs.contains(def_id) {
            return detail;
        }
        if gb.pure_struct_defs.contains(def_id) {
            return DirectEffectDetail::PURE;
        }
    }
    if matches!(gb.ast.expr(receiver), Some(Expr::Record(_))) {
        return DirectEffectDetail::PURE;
    }
    if let Some(rty) = gb.env.expr_types.get(receiver.0).copied()
        && is_known_pure_record_type(&gb.env.arena, rty)
    {
        return DirectEffectDetail::PURE;
    }
    detail
}

fn is_known_pure_record_type(arena: &TypeArena, root: CheckedTypeId) -> bool {
    let mut stack = vec![root];
    let mut saw_record = false;
    for _ in 0..64 {
        let Some(tid) = stack.pop() else {
            return saw_record;
        };
        match arena.get(tid) {
            Some(TypeNode::Record(_)) => saw_record = true,
            Some(TypeNode::Mu { body, .. }) => stack.push(*body),
            Some(TypeNode::Union(members)) => stack.extend_from_slice(members),
            Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. } | TypeNode::Never) => {}
            _ => return false,
        }
    }
    false
}

/// Direct external read effects of a facet read (`main::files`, `main::args`,
/// `fs::dir`, `fs::bytes`, etc.).
pub(super) fn direct_facet_read_detail(
    gb: &GraphBuild<'_>,
    receiver: ExprId,
    facet: SymId,
) -> DirectEffectDetail {
    if let Some((def_id, dir)) = expr_port_def_and_dir(gb, receiver) {
        return port_interaction_detail(gb, def_id, dir, false);
    }
    let fname = gb.interner.resolve(facet).unwrap_or("");
    if !matches!(
        fname,
        "files" | "dir" | "args" | "bytes" | "env" | "stdin" | "clock"
    ) {
        return DirectEffectDetail::PURE;
    }
    if is_external_root_receiver(gb, receiver) {
        return if matches!(fname, "args" | "env") {
            DirectEffectDetail::READS_ORDER_INDEP
        } else {
            DirectEffectDetail::READS_ORDER_DEP
        };
    }
    DirectEffectDetail::PURE
}

/// Direct external read effects of reading a scoped bound port or indexing a port/store.
pub(super) fn direct_name_or_index_detail(
    gb: &GraphBuild<'_>,
    expr_id: ExprId,
) -> DirectEffectDetail {
    match gb.ast.expr(expr_id) {
        Some(Expr::Name(_)) => expr_port_def_and_dir(gb, expr_id)
            .filter(|(_, d)| !matches!(d, PortDirection::OutStream))
            .map_or(DirectEffectDetail::PURE, |(def_id, d)| {
                port_interaction_detail(gb, def_id, d, false)
            }),
        Some(Expr::Index { receiver, .. }) => {
            if let Some((def_id, dir)) = expr_port_def_and_dir(gb, *receiver)
                && !matches!(dir, PortDirection::OutStream)
            {
                return port_interaction_detail(gb, def_id, dir, false);
            }
            if is_builtin_or_unresolved_callee(gb.resolved, *receiver)
                && let Some(Expr::Name(sym)) = gb.ast.expr(*receiver)
            {
                match gb.interner.resolve(*sym) {
                    Some("env") => return DirectEffectDetail::READS_ORDER_INDEP,
                    Some("fs" | "store") => return DirectEffectDetail::READS_ORDER_DEP,
                    _ => {}
                }
            }
            DirectEffectDetail::PURE
        }
        _ => DirectEffectDetail::PURE,
    }
}

fn port_interaction_detail(
    gb: &GraphBuild<'_>,
    def_id: zed_resolve::DefId,
    dir: PortDirection,
    is_write: bool,
) -> DirectEffectDetail {
    let eff = ExternalEffects::from_port_direction(dir, is_write);
    let commute = gb.port_commutes.get(&def_id).copied().unwrap_or_default();
    let is_clock = gb
        .resolved
        .def(def_id)
        .and_then(|d| gb.interner.resolve(d.name))
        .is_some_and(is_clock_name);
    let reads_order_dep =
        eff.reads_external && (is_clock || !gb.order_independent_ports.contains(&def_id));
    let writes_non_keypath = eff.writes_external
        && !matches!(commute, PortCommuteFacet::All | PortCommuteFacet::Keypath);
    DirectEffectDetail {
        effects: eff,
        reads_order_dep,
        writes_non_keypath,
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

fn expr_port_def_and_dir(
    gb: &GraphBuild<'_>,
    eid: ExprId,
) -> Option<(zed_resolve::DefId, PortDirection)> {
    if let Some(Resolution::Single(def_id)) = gb.resolved.expr_resolution(eid) {
        return gb.port_dirs.get(def_id).copied().map(|dir| (*def_id, dir));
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
