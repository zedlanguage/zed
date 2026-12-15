//! Dead-branch-excluded structural capability summaries ([`CapabilitySummary`]),
//! manifest-driven capability policy enforcement, structural port-parameter
//! exemption, and `main` non-value checking (`design/04-04 §6.2`,
//! `design/03-06 §6.2, §6.4 & §6.10`, `design/05-02 §2.1 & §2.5`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_diag::DiagDoc;
use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_resolve::{Capability, DefId, PackageManifest, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Expr, ExprId, PushTarget, Type as AstType, TypeId,
};

use crate::effects::{
    ExternalEffects, FactSummary, builtin_call_effect_detail, is_builtin_or_unresolved_callee,
};

use super::{E_CAPABILITY_DENIED, E_CAPABILITY_MAIN_VALUE};

const CAP_SUMMARY_HASH_TAG: &str = "zed.check.cap.summary.v1";

/// Quiescent, dead-branch-excluded capability summary published per definition,
/// expression, or lambda (`design/05-02 §2.1 & §2.10`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapabilitySummary {
    /// External effects inherited from [`crate::effects::EffectTable`].
    pub effects: ExternalEffects,
    /// Canonically sorted, deduplicated ambient capabilities demanded on live paths.
    pub required: Vec<Capability>,
    /// Structural port parameters passed as arguments (require NO ambient grant, `§6.10`).
    pub passed_port_params: Vec<SymId>,
    /// Framed BLAKE3 digest over `(effects, required)` for `O(1)` early cutoff.
    pub digest: Digest,
}

impl Default for CapabilitySummary {
    fn default() -> Self {
        Self {
            effects: ExternalEffects::PURE,
            required: Vec::new(),
            passed_port_params: Vec::new(),
            digest: Digest::ZERO,
        }
    }
}

impl CapabilitySummary {
    /// Returns `true` iff zero ambient capabilities are demanded along live paths.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.required.is_empty()
    }

    /// Returns `true` in `O(log k)` (`0 B`) iff `cap` is demanded on live paths.
    #[must_use]
    pub fn has_capability(&self, cap: &Capability) -> bool {
        self.required.binary_search(cap).is_ok()
    }

    /// Joins `other`'s effects and required capabilities into `self` in-place in `O(n + m)`.
    pub fn join_in_place(&mut self, other: &Self) {
        self.effects |= other.effects;
        if other.required.is_empty() {
            return;
        }
        if self.required.is_empty() {
            self.required.clone_from(&other.required);
            return;
        }
        let mut merged = Vec::with_capacity(self.required.len() + other.required.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.required.len() && j < other.required.len() {
            match self.required[i].cmp(&other.required[j]) {
                std::cmp::Ordering::Less => {
                    merged.push(self.required[i].clone());
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    merged.push(other.required[j].clone());
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    merged.push(self.required[i].clone());
                    i += 1;
                    j += 1;
                }
            }
        }
        merged.extend_from_slice(&self.required[i..]);
        merged.extend_from_slice(&other.required[j..]);
        self.required = merged;
    }

    /// Recomputes [`Self::digest`] deterministically from `(effects, required)`.
    pub fn refresh_digest(&mut self) {
        let mut h = Hasher::new(Domain::Zir);
        h.write_str(CAP_SUMMARY_HASH_TAG);
        h.write_bool(self.effects.reads_external);
        h.write_bool(self.effects.writes_external);
        h.write_u64(self.required.len() as u64);
        for cap in &self.required {
            h.write_str(&cap.to_string());
        }
        self.digest = h.finish();
    }

    /// Merges demanded capabilities into a [`FactSummary`] for `zed-stage` waves.
    pub fn merge_into_fact_summary(&self, interner: &mut Interner, dst: &mut FactSummary) {
        let mut syms: Vec<SymId> = self
            .required
            .iter()
            .map(|c| interner.intern(&c.to_string()))
            .collect();
        syms.sort_unstable();
        syms.dedup();
        let mut delta = FactSummary::empty();
        delta.effects = self.effects;
        delta.capability_grants = syms;
        dst.join_in_place(&delta);
    }
}

/// Capability-grant policy governing which ambient capabilities a unit may reach.
#[derive(Clone, Debug, Default)]
pub struct CapabilityPolicy {
    /// Allowed ambient capabilities when [`Self::enforce`] is `true`.
    pub allowed: BTreeSet<Capability>,
    /// When `false`, summaries are computed without rejecting ungranted capabilities.
    pub enforce: bool,
    /// Canonical dotted unit path used for canonical `grants = "...";` repairs.
    pub unit_path: String,
    /// Optional owning package manifest used to format repair suggestions.
    pub manifest: Option<PackageManifest>,
}

impl CapabilityPolicy {
    /// Non-enforcing policy that computes quiescent summaries only.
    #[must_use]
    pub fn collect_only() -> Self {
        Self::default()
    }

    /// Enforcing policy permitting ONLY the explicitly listed capabilities.
    #[must_use]
    pub fn allow_only(
        unit_path: impl Into<String>,
        allowed: impl IntoIterator<Item = Capability>,
    ) -> Self {
        Self {
            allowed: allowed.into_iter().collect(),
            enforce: true,
            unit_path: unit_path.into(),
            manifest: None,
        }
    }

    /// Enforcing policy derived directly from a parsed [`PackageManifest`] for `unit_path`.
    #[must_use]
    pub fn from_manifest(manifest: &PackageManifest, unit_path: &[String]) -> Self {
        Self {
            allowed: manifest.granted_for_unit(unit_path),
            enforce: true,
            unit_path: unit_path.join("."),
            manifest: Some(manifest.clone()),
        }
    }

    /// Returns `true` iff `cap` is permitted under this policy.
    #[must_use]
    pub fn allows(&self, cap: &Capability) -> bool {
        !self.enforce || self.allowed.contains(cap)
    }

    /// Formats a canonical `grants = "...";` manifest line adding `cap`.
    #[must_use]
    pub fn suggest_grant_line(&self, cap: &Capability) -> String {
        let target = if self.unit_path.is_empty() {
            "app"
        } else {
            self.unit_path.as_str()
        };
        if let Some(ref m) = self.manifest {
            m.format_grant_addition(target, cap)
        } else {
            PackageManifest::default().format_grant_addition(target, cap)
        }
    }
}

/// Structured violation emitted when live code reaches an ungranted ambient capability.
#[derive(Clone, Debug)]
pub struct CapabilityViolation {
    /// Enclosing declaration name.
    pub decl_name: String,
    /// Ungranted capability demanded along a live path.
    pub capability: Capability,
    /// Live call chain reaching the capability.
    pub call_chain: Vec<String>,
    /// Source span of the capability-demanding construct.
    pub span: Span,
    /// Canonical `grants = "...";` manifest line repairing this refusal.
    pub suggested_grant_line: String,
    /// Formatted compiler diagnostic.
    pub diag: DiagDoc,
}

/// Kind of forbidden `main` misuse (`design/03-06 §6.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MainMisuseKind {
    /// Direct invocation `main(...)`.
    CalledAsFunction,
    /// Bare first-class value reference (`g = main`) outside `main::args` / `main::files`.
    UsedAsValue,
}

/// Returns `true` when an AST type names a structural port carrier passed as a parameter
/// (`MainArgs`, `Files`, `Socket`, `Stream`, `Process`, etc.).
#[must_use]
pub(super) fn ast_type_is_port_param(ast: &AstArena, tid: TypeId, interner: &Interner) -> bool {
    match ast.ty(tid) {
        Some(AstType::Name(path) | AstType::Apply { path, .. }) => path
            .last()
            .and_then(|&s| interner.resolve(s))
            .is_some_and(|n| {
                matches!(
                    n,
                    "MainArgs"
                        | "Files"
                        | "Socket"
                        | "Stream"
                        | "Process"
                        | "Clock"
                        | "Random"
                        | "Store"
                        | "Stdio"
                        | "Env"
                )
            }),
        _ => false,
    }
}

/// Extracts explicit capability demands from declaration annotations (`@foreign`,
/// `@store`, `@grants`, `@capability`).
pub(super) fn collect_decl_annot_capabilities(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
    out: &mut Vec<(Capability, Span)>,
) {
    for annot in annots {
        let name = interner.resolve(annot.name).unwrap_or("");
        match name {
            "foreign" => {
                let lib = first_arg_text(ast, &annot.args, interner).unwrap_or("c");
                out.push((Capability::Foreign(lib.to_owned()), annot.span));
            }
            "store" => {
                let backend = first_arg_text(ast, &annot.args, interner).unwrap_or("default");
                out.push((Capability::Store(backend.to_owned()), annot.span));
            }
            "grants" | "capability" | "cap" => {
                for arg in &annot.args {
                    if let Some(cap) = arg
                        .value
                        .and_then(|v| expr_arg_text(ast, v, interner))
                        .and_then(|t| Capability::parse(t).ok())
                    {
                        out.push((cap, annot.span));
                    }
                }
            }
            _ => {}
        }
    }
}

/// Extracts direct ambient capability demands on a single live expression while
/// exempting passed-in structural port parameters (`design/03-06 §6.10`).
pub(super) fn direct_expr_capabilities(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    passed_port_defs: &FastHashSet<DefId>,
    eid: ExprId,
    interner: &Interner,
    out: &mut Vec<(Capability, Span)>,
) {
    let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::ReadFacet { receiver, facet } => {
            let fname = interner.resolve(*facet).unwrap_or("");
            if is_root_name(ast, *receiver, interner, "main") {
                match fname {
                    "args" => out.push((Capability::Port("MainArgs".to_owned()), span)),
                    "files" => out.push((Capability::Port("Files".to_owned()), span)),
                    other if !other.is_empty() => {
                        out.push((Capability::Port(other.to_owned()), span))
                    }
                    _ => {}
                }
            } else if is_root_name(ast, *receiver, interner, "fs")
                && matches!(fname, "dir" | "bytes")
            {
                out.push((Capability::Port("Files".to_owned()), span));
            }
        }
        Expr::Call { callee, .. } => {
            if let Some(Expr::Name(sym)) = ast.expr(*callee)
                && is_builtin_or_unresolved_callee(resolved, *callee)
                && let Some(name) = interner.resolve(*sym)
                && let Some(cap) = builtin_ambient_capability(name)
            {
                out.push((cap, span));
            }
        }
        Expr::WithFacet { facet, args, .. } => match interner.resolve(*facet) {
            Some("store") => {
                let backend = first_arg_text(ast, args, interner).unwrap_or("default");
                out.push((Capability::Store(backend.to_owned()), span));
            }
            Some("capability" | "grants" | "cap") => {
                for arg in args {
                    if let Some(cap) = arg
                        .value
                        .and_then(|v| expr_arg_text(ast, v, interner))
                        .and_then(|t| Capability::parse(t).ok())
                    {
                        out.push((cap, span));
                    }
                }
            }
            _ => {}
        },
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            if expr_resolves_to_passed_port(resolved, passed_port_defs, *receiver) {
                return;
            }
            if is_root_name(ast, *receiver, interner, "fs")
                && matches!(interner.resolve(*field), Some("files" | "dir"))
            {
                out.push((Capability::Port("Files".to_owned()), span));
            }
        }
        _ => {}
    }
}

/// Extracts ambient capability demands on a push statement, exempting pushes
/// targeting passed-in structural port parameters (e.g., `m.stdout <- ...`).
pub(super) fn push_target_ambient_capability(
    target: &PushTarget,
    passed_port_names: &FastHashSet<SymId>,
    interner: &Interner,
) -> Option<Capability> {
    if let Some(first) = target.path.first()
        && passed_port_names.contains(first)
    {
        return None;
    }
    if target
        .path
        .first()
        .and_then(|&s| interner.resolve(s))
        .is_some_and(|n| n == "fs" || n == "main")
    {
        if target
            .port
            .and_then(|s| interner.resolve(s))
            .is_some_and(|p| matches!(p, "files" | "dir" | "bytes"))
        {
            return Some(Capability::Port("Files".to_owned()));
        }
        if target.path.first().and_then(|&s| interner.resolve(s)) == Some("fs") {
            return Some(Capability::Port("Files".to_owned()));
        }
    }
    None
}

/// Checks for forbidden `main(...)` call or first-class value use of `main`
/// (`design/03-06 §6.4`: `main` is never callable or a value; only `main::args`
/// and `main::files` are valid reads).
#[must_use]
pub(super) fn make_main_misuse_diag(kind: MainMisuseKind, span: Span) -> DiagDoc {
    let msg = match kind {
        MainMisuseKind::CalledAsFunction => {
            "`main` is never callable; extract shared logic into a helper function"
        }
        MainMisuseKind::UsedAsValue => {
            "`main` cannot be used as a first-class value; only `main::args` and `main::files` are permitted"
        }
    };
    DiagDoc::error(E_CAPABILITY_MAIN_VALUE, span, msg)
        .with_note("see `design/03-06 §6.4`: `main` is strictly a program entry point")
}

pub(super) fn make_capability_violation(
    decl_name: &str,
    cap: Capability,
    call_chain: Vec<String>,
    span: Span,
    policy: &CapabilityPolicy,
) -> CapabilityViolation {
    let suggested = policy.suggest_grant_line(&cap);
    let chain_txt = call_chain.join(" -> ");
    let diag = DiagDoc::error(
        E_CAPABILITY_DENIED,
        span,
        format!(
            "ungranted capability `{cap}` reached from `{decl_name}` along live call path `{chain_txt}`"
        ),
    )
    .with_note(format!(
        "grant `{cap}` explicitly in `zed.manifest` ({suggested}) or pass the port structurally as a parameter"
    ));
    CapabilityViolation {
        decl_name: decl_name.to_owned(),
        capability: cap,
        call_chain,
        span,
        suggested_grant_line: suggested,
        diag,
    }
}

pub(super) fn builtin_ambient_capability(name: &str) -> Option<Capability> {
    match name {
        "now" | "wallTime" | "clockNow" | "systemZone" | "clock" | "monoTime" | "instant"
        | "osMonotonicTime" | "sleep" => Some(Capability::Port("Clock".to_owned())),
        "randomBytes" | "rand" | "random" | "osEntropy" => {
            Some(Capability::Port("Random".to_owned()))
        }
        "spawn" | "run" | "runProc" | "osSpawn" => Some(Capability::Port("Process".to_owned())),
        "connect" | "listen" | "netTcpListen" | "netTcpConnect" | "netTcpAccept" | "netTcpRecv"
        | "netTcpRecvBytes" | "netTcpSend" | "netTcpSendBytes" | "netLocalAddr" | "netUdpBind"
        | "netUdpRecvFrom" | "netUdpSendTo" | "netClose" => {
            Some(Capability::Port("Socket".to_owned()))
        }
        "readFile" | "writeFile" | "readBytes" | "writeBytes" | "readFileBytes"
        | "writeFileBytes" | "fileExists" | "renameFile" | "deleteFile" | "removeFile"
        | "mkdir" | "rmdir" | "readDir" => Some(Capability::Port("Files".to_owned())),
        "print" | "println" | "eprint" | "eprintln" | "readLine" | "readStdinBytes"
        | "logWrite" | "write" | "flush" | "close" | "osWrite" => {
            Some(Capability::Named("stdio".to_owned()))
        }
        "getEnv" | "envVar" => Some(Capability::Named("env".to_owned())),
        "pmu_open" | "pmu_start" | "pmu_stop_read" | "pmu_close" | "heap_alloc_bytes"
        | "heap_live_objects" => Some(Capability::Port("Pmu".to_owned())),
        "storeRead" | "storeGet" | "storeWrite" | "storeDelete" | "storeCommit"
        | "storeRollback" | "storePut" | "storeGen" | "storeNew" | "storeNewGen" | "storeBegin"
        | "store_open" | "store_begin" | "store_get" | "store_txn_get" | "store_put"
        | "store_delete" | "store_commit" | "store_rollback" | "store_checkpoint"
        | "store_migrate" | "store_close" | "commit" | "rollback" => {
            Some(Capability::Store("default".to_owned()))
        }
        _ => {
            let eff = builtin_call_effect_detail(name).effects;
            (eff.reads_external || eff.writes_external).then(|| Capability::Named(name.to_owned()))
        }
    }
}

fn expr_resolves_to_passed_port(
    resolved: &ResolvedUnit,
    passed_port_defs: &FastHashSet<DefId>,
    expr: ExprId,
) -> bool {
    matches!(
        resolved.expr_resolution(expr),
        Some(Resolution::Single(d)) if passed_port_defs.contains(d)
    )
}

fn is_root_name(ast: &AstArena, expr: ExprId, interner: &Interner, target: &str) -> bool {
    matches!(ast.expr(expr), Some(Expr::Name(s)) if interner.resolve(*s) == Some(target))
}

fn first_arg_text<'a>(ast: &AstArena, args: &[CallArg], interner: &'a Interner) -> Option<&'a str> {
    let val = args.first()?.value?;
    expr_arg_text(ast, val, interner)
}

fn expr_arg_text<'a>(ast: &AstArena, eid: ExprId, interner: &'a Interner) -> Option<&'a str> {
    match ast.expr(eid) {
        Some(Expr::String(s)) => interner.resolve(*s).map(|t| t.trim_matches('"')),
        Some(Expr::Atom(s) | Expr::Name(s)) => interner.resolve(*s),
        _ => None,
    }
}
