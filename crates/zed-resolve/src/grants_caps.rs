//! Capability-name classifiers and declaration display helpers backing
//! [`crate::grants_scan`] and [`crate::grants_graph`].

use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId};
use zed_syntax::decode_string_literal;

use crate::grants::DirectCapabilityUse;
use crate::lookup::{ResolvedWorkspace, UnitResolution};
use crate::manifest::Capability;
use crate::model::{DefKind, Resolution};

const UNDECODABLE_CAP_ARG: &str = "<undecodable>";

fn is_effect_only_foreign_annot(
    annot: &Annot,
    arena: &AstArena,
    interner: &StringInterner,
) -> bool {
    !annot.args.is_empty()
        && annot.args.iter().all(|arg| {
            matches!(
                arg.label.map(|s| interner.resolve_or_empty(s)),
                Some(
                    "pure"
                        | "readOnly"
                        | "readsExternal"
                        | "writesExternal"
                        | "orderIndependent"
                        | "commutes"
                )
            ) && arg
                .value
                .is_none_or(|eid| matches!(arena.expr(eid), Some(Expr::Bool(_) | Expr::Atom(_))))
        })
}

fn decode_call_arg_string(
    arg: &CallArg,
    arena: &AstArena,
    interner: &StringInterner,
) -> Option<String> {
    let expr = arg.value.and_then(|eid| arena.expr(eid))?;
    match expr {
        Expr::String(sym) => decode_string_literal(interner.resolve_or_empty(*sym)),
        _ => None,
    }
}

fn extract_foreign_library_arg(
    annot: &Annot,
    arena: &AstArena,
    interner: &StringInterner,
) -> Option<String> {
    let mut explicit_lib: Option<String> = None;
    let mut explicit_lib_count = 0usize;
    let mut first_pos: Option<Option<String>> = None;
    for arg in &annot.args {
        match arg.label.map(|s| interner.resolve_or_empty(s)) {
            Some("lib" | "library") => {
                explicit_lib_count += 1;
                if explicit_lib_count > 1 {
                    return None;
                }
                explicit_lib = Some(decode_call_arg_string(arg, arena, interner)?);
            }
            None if first_pos.is_none() => {
                first_pos = Some(decode_call_arg_string(arg, arena, interner));
            }
            _ => {}
        }
    }
    explicit_lib.or_else(|| first_pos.flatten())
}

pub(crate) fn collect_annot_caps(
    annot: &Annot,
    arena: &AstArena,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
) {
    let name = interner.resolve_or_empty(annot.name);
    if name == "foreign" && is_effect_only_foreign_annot(annot, arena, interner) {
        return;
    }
    let decoded = if name == "foreign" {
        extract_foreign_library_arg(annot, arena, interner)
    } else {
        annot
            .args
            .first()
            .and_then(|a| decode_call_arg_string(a, arena, interner))
    };
    let fail_closed = || UNDECODABLE_CAP_ARG.to_owned();
    let capability = match (name, decoded) {
        ("foreign", d) => Capability::Foreign(d.unwrap_or_else(fail_closed)),
        ("store", d) => Capability::Store(d.unwrap_or_else(fail_closed)),
        ("port", d) => Capability::Port(d.unwrap_or_else(fail_closed)),
        ("capability" | "requires", d) => d
            .and_then(|raw| Capability::parse(&raw).ok())
            .unwrap_or_else(|| Capability::Named(fail_closed())),
        _ => return,
    };
    caps.push(DirectCapabilityUse {
        capability,
        span: annot.span,
    });
}

/// Records `store(<backend>)` capability demand on `with store(...)` facet expressions
/// (`design/03-06 §§6.8, 6.10`), failing closed to `<unknown>` if the backend is dynamic.
pub(crate) fn record_with_facet_cap(
    arena: &AstArena,
    facet: SymId,
    args: &[CallArg],
    span: Span,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
) {
    if interner.resolve_or_empty(facet) != "store" {
        return;
    }
    let backend = args
        .first()
        .and_then(|a| a.value)
        .and_then(|e| arena.expr(e))
        .and_then(|expr| match expr {
            Expr::Call { callee, .. } => match arena.expr(*callee) {
                Some(Expr::Name(sym)) => Some(*sym),
                _ => None,
            },
            Expr::Name(sym) => Some(*sym),
            _ => None,
        })
        .map_or_else(
            || "<unknown>".to_owned(),
            |sym| interner.resolve_or_empty(sym).to_owned(),
        );
    caps.push(DirectCapabilityUse {
        capability: Capability::Store(backend),
        span,
    });
}

pub(crate) fn check_push_target_cap(
    path: &[SymId],
    port: Option<SymId>,
    span: Span,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
) {
    for &seg in path.iter().chain(port.iter()) {
        if let Some(cap) = port_member_capability(interner.resolve_or_empty(seg)) {
            caps.push(DirectCapabilityUse {
                capability: cap,
                span,
            });
            return;
        }
    }
}

/// Returns `true` when `receiver` of `receiver.field` denotes a unit qualifier
/// or ambient prelude port rather than an ordinary user struct/record value.
pub(crate) fn receiver_is_ambient_port(
    arena: &AstArena,
    receiver: ExprId,
    interner: &StringInterner,
    unit_res: Option<&UnitResolution>,
    workspace: Option<&ResolvedWorkspace>,
) -> bool {
    if let (Some(ures), Some(ws)) = (unit_res, workspace) {
        return match ures.expr_resolution(receiver) {
            Some(Resolution::UnitQual(_)) => true,
            Some(Resolution::Single(def_id)) => ws
                .defs
                .get(*def_id)
                .is_some_and(|info| matches!(info.kind, DefKind::Prelude { .. })),
            _ => false,
        };
    }
    let Some(Expr::Name(sym)) = arena.expr(receiver) else {
        return false;
    };
    matches!(
        interner.resolve_or_empty(*sym),
        "io" | "sys" | "os" | "std" | "stdio" | "fs" | "net" | "env" | "port"
    )
}

pub(crate) fn port_member_capability(name: &str) -> Option<Capability> {
    match name {
        "stdout" | "stderr" | "stdin" => Some(Capability::Named("stdio".to_owned())),
        "files" | "fs" => Some(Capability::Port("Files".to_owned())),
        "socket" | "net" => Some(Capability::Port("Socket".to_owned())),
        "pmu" => Some(Capability::Port("Pmu".to_owned())),
        _ => None,
    }
}

pub(crate) fn facet_port_capability(facet: &str) -> Option<Capability> {
    match facet {
        "files" => Some(Capability::Port("Files".to_owned())),
        "args" => Some(Capability::Port("MainArgs".to_owned())),
        _ => None,
    }
}

/// Returns the ambient capability required by a direct call to builtin `name`, if any
/// (`design/03-06 §6.10`).
#[must_use]
pub fn builtin_call_capability(name: &str) -> Option<Capability> {
    match name {
        "print" | "println" | "eprint" | "eprintln" | "readLine" | "readStdinBytes" => {
            Some(Capability::Named("stdio".to_owned()))
        }
        "readFile" | "writeFile" | "readBytes" | "writeBytes" | "readFileBytes"
        | "writeFileBytes" | "openFile" | "deleteFile" | "removeFile" | "mkdir" | "rmdir"
        | "readDir" | "fileExists" => Some(Capability::Port("Files".to_owned())),
        "now" | "wallTime" | "clockNow" | "monotonicNow" | "systemZone" | "sleep" | "clock" => {
            Some(Capability::Port("Clock".to_owned()))
        }
        "randomBytes" => Some(Capability::Port("Random".to_owned())),
        "connect" | "listen" | "netTcpListen" | "netTcpConnect" | "netTcpAccept" | "netTcpSend"
        | "netTcpRecv" | "netTcpSendBytes" | "netTcpRecvBytes" | "netLocalAddr" | "netUdpBind"
        | "netUdpSendTo" | "netUdpRecvFrom" | "netClose" => {
            Some(Capability::Port("Socket".to_owned()))
        }
        "spawn" | "run" | "osSpawn" | "runProc" => Some(Capability::Port("Process".to_owned())),
        "logWrite" => Some(Capability::Named("log".to_owned())),
        "getEnv" | "envVar" => Some(Capability::Named("env".to_owned())),
        "pmu_open" | "pmu_start" | "pmu_stop_read" | "pmu_close" | "heap_alloc_bytes"
        | "heap_live_objects" => Some(Capability::Port("Pmu".to_owned())),
        _ => None,
    }
}

pub(crate) fn unwrap_decl_annots(arena: &AstArena, mut id: DeclId, out: &mut Vec<Annot>) -> DeclId {
    while let Some(Decl::Annotated { annots, decl }) = arena.decl(id) {
        out.extend(annots.iter().cloned());
        id = *decl;
    }
    id
}

pub(crate) fn decl_display_name(arena: &AstArena, id: DeclId, interner: &StringInterner) -> String {
    match arena.decl(id) {
        Some(
            Decl::Function { name, .. }
            | Decl::Method { name, .. }
            | Decl::Struct { name, .. }
            | Decl::TypeAlias { name, .. }
            | Decl::IndexedDef { name, .. }
            | Decl::Signature { name, .. },
        ) => interner.resolve_or_empty(*name).to_owned(),
        Some(Decl::Bind { targets, .. }) => targets
            .iter()
            .find_map(|t| match t {
                BindTarget::Name(s) => Some(interner.resolve_or_empty(*s).to_owned()),
                BindTarget::Wild => None,
            })
            .unwrap_or_else(|| "<bind>".to_owned()),
        _ => "<unit>".to_owned(),
    }
}

pub(crate) fn decl_is_local(arena: &AstArena, id: DeclId) -> bool {
    matches!(
        arena.decl(id),
        Some(
            Decl::Function { local: true, .. }
                | Decl::Method { local: true, .. }
                | Decl::Struct { local: true, .. }
                | Decl::TypeAlias { local: true, .. }
                | Decl::Bind { local: true, .. }
                | Decl::IndexedDef { local: true, .. }
                | Decl::Signature { local: true, .. }
        )
    )
}

pub(crate) fn is_zero_arg_pmu_builtin(name: &str) -> bool {
    matches!(name, "pmu_open" | "heap_alloc_bytes" | "heap_live_objects")
}

fn is_user_def(
    def: crate::model::DefId,
    ws: &crate::lookup::ResolvedWorkspace,
    allow_method: bool,
) -> bool {
    ws.defs.get(def).is_some_and(|info| {
        !matches!(info.kind, crate::model::DefKind::Prelude { .. })
            && (allow_method || !matches!(info.kind, crate::model::DefKind::Method { .. }))
    })
}

fn check_user_defs(
    defs: crate::overload::CandidateView<'_>,
    ws: &crate::lookup::ResolvedWorkspace,
    allow_method: bool,
    require_all: bool,
) -> bool {
    !defs.is_empty()
        && if require_all {
            defs.iter().all(|d| is_user_def(*d, ws, allow_method))
        } else {
            defs.iter().any(|d| is_user_def(*d, ws, allow_method))
        }
}

pub(crate) fn are_all_user_defs(
    defs: crate::overload::CandidateView<'_>,
    ws: &crate::lookup::ResolvedWorkspace,
    allow_method: bool,
) -> bool {
    check_user_defs(defs, ws, allow_method, true)
}

fn resolution_matches_user_defs(
    res: &crate::model::Resolution,
    ws: &crate::lookup::ResolvedWorkspace,
    allow_method: bool,
    require_all: bool,
) -> bool {
    match res {
        crate::model::Resolution::Single(def_id) => check_user_defs(
            crate::overload::CandidateView::new(std::slice::from_ref(def_id), &[]),
            ws,
            allow_method,
            require_all,
        ),
        crate::model::Resolution::Overload(set_id)
        | crate::model::Resolution::Ufcs {
            candidates: set_id, ..
        } => ws
            .overloads
            .get(*set_id)
            .is_some_and(|set| check_user_defs(set.candidates, ws, allow_method, require_all)),
        crate::model::Resolution::UnitQual(_) | crate::model::Resolution::Error => false,
    }
}

pub(crate) fn has_any_user_def(
    res: &crate::model::Resolution,
    ws: &crate::lookup::ResolvedWorkspace,
    allow_method: bool,
) -> bool {
    resolution_matches_user_defs(res, ws, allow_method, false)
}

pub(crate) fn is_shadowed_by_user(
    res: &crate::model::Resolution,
    ws: &crate::lookup::ResolvedWorkspace,
    allow_method: bool,
) -> bool {
    resolution_matches_user_defs(res, ws, allow_method, true)
}

pub(crate) fn record_resolution_callees(
    res: &crate::model::Resolution,
    workspace: &crate::lookup::ResolvedWorkspace,
    callees: &mut Vec<crate::model::DefId>,
) {
    match res {
        crate::model::Resolution::Single(d) => callees.push(*d),
        crate::model::Resolution::Overload(set_id)
        | crate::model::Resolution::Ufcs {
            candidates: set_id, ..
        } => {
            if let Some(set) = workspace.overloads.get(*set_id) {
                callees.extend(set.candidates.iter().copied());
            }
        }
        crate::model::Resolution::UnitQual(_) | crate::model::Resolution::Error => {}
    }
}

pub(crate) fn maybe_record_builtin_cap(
    sym: zed_intern::SymId,
    shadowed_by_user: bool,
    span: zed_span::Span,
    interner: &zed_intern::StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
) {
    if !shadowed_by_user && let Some(cap) = builtin_call_capability(interner.resolve_or_empty(sym))
    {
        caps.push(DirectCapabilityUse {
            capability: cap,
            span,
        });
    }
}
