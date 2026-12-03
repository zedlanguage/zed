//! Capability-name classifiers and declaration display helpers backing
//! [`crate::grants_scan`] and [`crate::grants_graph`].

use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BindTarget, Decl, DeclId, Expr, ExprId};

use crate::grants::DirectCapabilityUse;
use crate::lookup::{ResolvedWorkspace, UnitResolution};
use crate::manifest::Capability;
use crate::manifest_parse::unescape_zed_string;
use crate::model::{DefKind, Resolution};

pub(crate) fn collect_annot_caps(
    annot: &Annot,
    arena: &AstArena,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
) {
    let name = interner.resolve_or_empty(annot.name);
    let first_str = annot
        .args
        .first()
        .and_then(|a| a.value)
        .and_then(|eid| arena.expr(eid))
        .and_then(|expr| match expr {
            Expr::String(sym) => unescape_zed_string(interner.resolve_or_empty(*sym)).ok(),
            _ => None,
        });
    let cap = match (name, first_str) {
        ("foreign", Some(lib)) => Some(Capability::Foreign(lib)),
        ("store", Some(backend)) => Some(Capability::Store(backend)),
        ("port", Some(kind)) => Some(Capability::Port(kind)),
        ("capability" | "requires", Some(raw)) => Capability::parse(&raw).ok(),
        _ => None,
    };
    if let Some(capability) = cap {
        caps.push(DirectCapabilityUse {
            capability,
            span: annot.span,
        });
    }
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
        "files" | "fs" => Some(Capability::Named("fs".to_owned())),
        "socket" | "net" => Some(Capability::Named("net".to_owned())),
        _ => None,
    }
}

pub(crate) fn facet_port_capability(facet: &str) -> Option<Capability> {
    match facet {
        "files" => Some(Capability::Named("fs".to_owned())),
        "args" => Some(Capability::Port("MainArgs".to_owned())),
        _ => None,
    }
}

pub(crate) fn builtin_call_capability(name: &str) -> Option<Capability> {
    match name {
        "print" | "println" | "eprintln" | "readLine" => {
            Some(Capability::Named("stdio".to_owned()))
        }
        "readFile" | "writeFile" | "openFile" => Some(Capability::Named("fs".to_owned())),
        "now" | "wallTime" | "monotonicNow" | "systemZone" | "sleep" => {
            Some(Capability::Named("clock".to_owned()))
        }
        "randomBytes" => Some(Capability::Named("rand".to_owned())),
        "connect" | "listen" => Some(Capability::Named("net".to_owned())),
        "spawn" | "osSpawn" => Some(Capability::Named("proc".to_owned())),
        "getEnv" => Some(Capability::Named("env".to_owned())),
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

pub(crate) fn are_all_user_defs(
    defs: crate::overload::CandidateView<'_>,
    ws: &crate::lookup::ResolvedWorkspace,
    allow_method: bool,
) -> bool {
    !defs.is_empty()
        && defs.iter().all(|d| {
            ws.defs.get(*d).is_some_and(|info| {
                !matches!(info.kind, crate::model::DefKind::Prelude { .. })
                    && (allow_method || !matches!(info.kind, crate::model::DefKind::Method { .. }))
            })
        })
}

pub(crate) fn is_shadowed_by_user(
    res: &crate::model::Resolution,
    ws: &crate::lookup::ResolvedWorkspace,
    allow_method: bool,
) -> bool {
    match res {
        crate::model::Resolution::Single(def_id) => are_all_user_defs(
            crate::overload::CandidateView::new(std::slice::from_ref(def_id), &[]),
            ws,
            allow_method,
        ),
        crate::model::Resolution::Overload(set_id)
        | crate::model::Resolution::Ufcs {
            candidates: set_id, ..
        } => ws
            .overloads
            .get(*set_id)
            .is_some_and(|set| are_all_user_defs(set.candidates.view(), ws, allow_method)),
        crate::model::Resolution::UnitQual(_) | crate::model::Resolution::Error => false,
    }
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
