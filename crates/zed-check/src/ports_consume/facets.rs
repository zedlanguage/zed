//! Port facet extraction helpers for `check_unit_ports`
//! (`R5-03/ddg-static-gen-b`, `F-11`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};

use crate::ports::{
    Commutes, PortCommitStrength, PortDirection, PortFailureAction, PortKind, PortOverflowPolicy,
    PortSpec,
};

pub(crate) fn extract_port_spec_from_facets(
    ast: &AstArena,
    root: ExprId,
    name: SymId,
    interner: &Interner,
) -> Option<(PortSpec, bool)> {
    let mut cur = root;
    let mut saw_port = false;
    let mut has_retry = false;
    let mut spec = PortSpec {
        name,
        direction: PortDirection::OutStream,
        kind: PortKind::Output,
        commit_strength: PortCommitStrength::Transactional,
        commutes: Commutes::None,
        overflow: None,
        bound: None,
        has_coalesce: false,
        has_timeout: false,
        nonblocking: false,
        failure_action: PortFailureAction::Bubble,
        is_log: interner.resolve(name) == Some("log"),
        span: ast.expr_span(root).unwrap_or_else(Span::synthetic),
    };
    let mut chain = Vec::new();
    while let Some(Expr::WithFacet { base, facet, args }) = ast.expr(cur) {
        chain.push((*facet, args.as_slice()));
        cur = *base;
    }
    while let Some(Expr::Annotated { expr, .. }) = ast.expr(cur) {
        cur = *expr;
    }
    if let Some(Expr::ReadFacet { facet, .. }) = ast.expr(cur)
        && interner.resolve(*facet) == Some("frames")
    {
        return None;
    }
    for (facet, args) in chain.into_iter().rev() {
        let fname = interner.resolve(facet).unwrap_or("");
        let first_atom = args
            .first()
            .and_then(|a| a.value)
            .and_then(|e| match ast.expr(e) {
                Some(Expr::Atom(s)) => interner.resolve(*s),
                _ => None,
            });
        apply_port_facet(
            ast,
            interner,
            fname,
            args,
            first_atom,
            &mut spec,
            &mut saw_port,
            &mut has_retry,
        );
    }
    saw_port.then_some((spec, has_retry))
}

#[expect(
    clippy::too_many_arguments,
    reason = "port facet parser threads AST, interner, facet name/args, atom tag, spec, and flags"
)]
fn apply_port_facet(
    ast: &AstArena,
    interner: &Interner,
    fname: &str,
    args: &[CallArg],
    first_atom: Option<&str>,
    spec: &mut PortSpec,
    saw_port: &mut bool,
    has_retry: &mut bool,
) {
    match fname {
        "commutes" => {
            *saw_port = true;
            spec.commutes = match first_atom {
                Some("all") => Commutes::All,
                Some("interchangeable") => Commutes::Interchangeable,
                Some("keypath") => Commutes::Keypath,
                Some("distinctKeys") => Commutes::DistinctKeys,
                _ => Commutes::None,
            };
        }
        "overflow" => {
            *saw_port = true;
            spec.overflow = match first_atom {
                Some("block") => Some(PortOverflowPolicy::Block),
                Some("dropOldest") => Some(PortOverflowPolicy::DropOldest),
                Some("dropNewest") => Some(PortOverflowPolicy::DropNewest),
                Some("full") => Some(PortOverflowPolicy::Full),
                _ => None,
            };
        }
        "bound" => {
            *saw_port = true;
            if let Some(e) = args.first().and_then(|a| a.value)
                && let Some(n) = crate::descent::annots::const_eval_int(ast, interner, e)
            {
                spec.bound = Some(n.to_u64().unwrap_or(0));
            }
        }
        "coalesce" => {
            *saw_port = true;
            spec.has_coalesce = true;
        }
        "timeout" => {
            *saw_port = true;
            spec.has_timeout = true;
        }
        "nonblocking" => {
            *saw_port = true;
            spec.nonblocking = true;
        }
        "commit" => {
            *saw_port = true;
            spec.commit_strength = match first_atom {
                Some("raw") => PortCommitStrength::Raw,
                Some("idempotent") => PortCommitStrength::Idempotent,
                _ => PortCommitStrength::Transactional,
            };
        }
        "failure" => {
            *saw_port = true;
            if first_atom == Some("abortWave") {
                spec.failure_action = PortFailureAction::AbortWave;
            }
        }
        "portKind" => apply_port_kind(first_atom, spec, saw_port),
        "retry" | "hedge" => {
            *saw_port = true;
            *has_retry = true;
        }
        _ => {}
    }
}

fn apply_port_kind(first_atom: Option<&str>, spec: &mut PortSpec, saw_port: &mut bool) {
    *saw_port = true;
    match first_atom {
        Some("inStream" | "pausableInput") => {
            spec.direction = PortDirection::InStream;
            spec.kind = PortKind::PausableInput;
        }
        Some("listen") => {
            spec.direction = PortDirection::InStream;
            spec.kind = PortKind::Listen;
        }
        Some("call") => {
            spec.direction = PortDirection::Pull;
            spec.kind = PortKind::Call;
        }
        Some("nonPausingSource" | "clock") => {
            spec.direction = PortDirection::InStream;
            spec.kind = PortKind::NonPausingSource;
        }
        Some("signals") => {
            spec.direction = PortDirection::InStream;
            spec.kind = PortKind::Signals;
        }
        Some("log") => spec.is_log = true,
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::FileId;
    use zed_syntax::parse_module;

    fn find_with_facet(ast: &AstArena) -> ExprId {
        for raw in (0..ast.expr_count()).rev() {
            let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
            if matches!(ast.expr(eid), Some(Expr::WithFacet { .. })) {
                return eid;
            }
        }
        ExprId(u32::MAX)
    }

    #[test]
    fn frames_with_bound_zero_and_annotated_frames_are_not_port_specs() {
        for src in [
            "f() = { z = loop t { while t < 2; initial .k = 0; k' = k + 1; }; z::frames with bound(0) };",
            "f() = { z = loop t { while t < 2; initial .k = 0; k' = k + 1; }; (@doc(\"f\") z::frames) with bound(0) };",
        ] {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let wf = find_with_facet(&parsed.arena);
            let sym = interner.intern("b0");
            assert!(
                extract_port_spec_from_facets(&parsed.arena, wf, sym, &interner).is_none(),
                "loop ::frames with bound(0) must not be classified as a port descriptor: {src}"
            );
        }
    }

    #[test]
    fn real_port_with_bound_zero_remains_a_port_spec() {
        let mut interner = Interner::new();
        let src = "f(p: int) = p with bound(0);";
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let wf = find_with_facet(&parsed.arena);
        let sym = interner.intern("p");
        let (spec, has_retry) =
            extract_port_spec_from_facets(&parsed.arena, wf, sym, &interner).expect("port spec");
        assert_eq!(spec.bound, Some(0));
        assert!(!has_retry);
    }

    #[test]
    fn all_port_facet_variants_and_kinds_are_extracted() {
        let cases = [
            "f(p: int) = p with commutes(#all) with overflow(#block) with bound(4) with coalesce() with timeout() with nonblocking() with commit(#raw) with failure(#abortWave) with portKind(#inStream) with retry();",
            "f(p: int) = p with commutes(#interchangeable) with overflow(#dropOldest) with commit(#idempotent) with failure(#bubble) with portKind(#listen) with hedge();",
            "f(p: int) = p with commutes(#keypath) with overflow(#dropNewest) with commit(#transactional) with portKind(#call);",
            "f(p: int) = p with commutes(#distinctKeys) with overflow(#full) with portKind(#nonPausingSource);",
            "f(p: int) = p with commutes(#none) with overflow(#other) with portKind(#signals) with unknownFacet();",
            "f(p: int) = p with portKind(#log);",
            "f(p: int) = p with portKind(#other);",
        ];
        for src in cases {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let wf = find_with_facet(&parsed.arena);
            let sym = interner.intern("p");
            assert!(extract_port_spec_from_facets(&parsed.arena, wf, sym, &interner).is_some());
        }
    }
}
