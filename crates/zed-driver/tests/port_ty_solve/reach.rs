//! Trace resolved call expressions from the same entries the Rust differential invokes.

use super::*;
use std::collections::{BTreeMap, BTreeSet};
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{Decl, Expr, ExprId};

pub(super) fn check_reachability(ws: &zed_driver::LoadedWorkspace, root: &Path) -> TestRes {
    let resolved = ws.resolved.as_ref().ok_or("missing resolved workspace")?;
    let mut calls = BTreeMap::<DefId, Vec<DefId>>::new();
    let mut roots = BTreeMap::new();
    let mut declarations = BTreeMap::<_, Vec<_>>::new();
    for u in &ws.units {
        let ast = &u.parsed.arena;
        let resolution = resolved.units.get(u.id).ok_or("missing unit resolution")?;
        let mut spans = Vec::new();
        for &decl in &u.parsed.top_decls {
            if let Some(Decl::Function { name, .. } | Decl::Method { name, .. }) = ast.decl(decl) {
                let def = resolution.decl_def(decl).ok_or("unresolved function")?;
                let span = ast.decl_span(decl).ok_or("missing function span")?;
                spans.push((span, def));
                let name = ws.interner.resolve_or_empty(*name);
                declarations
                    .entry(&u.disk_path)
                    .or_default()
                    .push((def, name));
                if u.id == ws.entry_unit && PROBE_ENTRIES.contains(&name) {
                    roots.insert(name, def);
                }
            }
        }
        for raw in 0..u32::try_from(ast.expr_count())? {
            let expr = ExprId(raw);
            let Some(Expr::Call { callee, .. }) = ast.expr(expr) else {
                continue;
            };
            // Count only unambiguous calls. Imports, type references, name collisions and
            // candidate overloads alone cannot introduce a reachable edge.
            let Some(Resolution::Single(target)) = resolution.expr_resolution(*callee) else {
                continue;
            };
            let at = ast.expr_span(expr).ok_or("missing call span")?.start;
            let after = spans.partition_point(|(span, _)| span.start <= at);
            if let Some((span, owner)) = spans[..after].last()
                && at < span.end
            {
                calls.entry(*owner).or_default().push(*target);
            }
        }
    }
    let mut covered = BTreeMap::<DefId, BTreeSet<&str>>::new();
    for &entry in PROBE_ENTRIES {
        let mut pending = vec![*roots.get(entry).ok_or(entry)?];
        while let Some(def) = pending.pop() {
            if covered.entry(def).or_default().insert(entry)
                && let Some(children) = calls.get(&def)
            {
                pending.extend(children);
            }
        }
    }

    let mut modules = 0;
    let mut functions = 0;
    let mut missing = Vec::new();
    for rel in collect_type_files()? {
        if Path::new(&rel).starts_with("zed/selfhost/types/tests") {
            continue;
        }
        let path = root.join(&rel);
        // Inspect the source independently so removing an import also fails this assertion.
        if !fs::read_to_string(&path)?.lines().any(is_fn_start) {
            continue;
        }
        let defs = declarations
            .get(&path)
            .ok_or_else(|| format!("{rel}: missing solver module"))?;
        let mut entries = BTreeSet::new();
        for (def, name) in defs {
            if let Some(roots) = covered.get(def) {
                entries.extend(roots.iter().copied());
            } else {
                missing.push(format!("{rel}:{name}"));
            }
        }
        assert!(
            !entries.is_empty(),
            "{rel}: no function reached by a resolved differential call"
        );
        eprintln!("{rel} <- {entries:?}");
        modules += 1;
        functions += defs.len();
    }
    eprintln!(
        "{modules} solver modules; {} of {functions} function declarations reachable; missing: {missing:?}",
        functions - missing.len()
    );
    assert!(
        missing.is_empty(),
        "solver functions without differential callers: {missing:?}"
    );
    Ok(())
}
