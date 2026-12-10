//! Trace resolved references from the entries of every probe file the Rust differential invokes.
//!
//! An edge runs from a function to every top-level function it names with an unambiguous
//! resolution: direct calls, single-candidate UFCS calls, and function values stored in the
//! parser hook record (`parser/wire.zed`), which the parser later calls through a field.

use super::*;
use std::collections::{BTreeMap, BTreeSet};
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{Decl, Expr, ExprId};

/// A top-level function: its file, the byte offset of its declaration, and its name.
type FnKey = (PathBuf, u32, String);

/// Checks that every function of the port is reachable from the entries of some probe workspace.
pub(super) fn check_reachability(
    units: &[(zed_driver::LoadedWorkspace, &[&str])],
    root: &Path,
) -> TestRes {
    let mut covered = BTreeSet::<FnKey>::new();
    let mut declared = BTreeMap::<PathBuf, BTreeSet<FnKey>>::new();
    for (ws, entries) in units {
        trace(ws, entries, &mut covered, &mut declared)?;
    }
    let (mut modules, mut functions) = (0, 0);
    let mut missing = Vec::new();
    for rel in syntax_files()? {
        let rel_path = Path::new(&rel);
        if rel_path.starts_with(format!("{SYNTAX_ROOT}/tests"))
            || rel == format!("{SYNTAX_ROOT}/corpus.zed")
            || rel == format!("{SYNTAX_ROOT}/format.zed")
            || rel_path.starts_with(format!("{SYNTAX_ROOT}/format"))
            || rel == format!("{SYNTAX_ROOT}/user_grammar.zed")
            || rel_path.starts_with(format!("{SYNTAX_ROOT}/user_grammar"))
        {
            continue;
        }
        let path = root.join(&rel);
        // Inspect the source independently so removing an import also fails this assertion.
        if !fs::read_to_string(&path)?.lines().any(is_fn_start) {
            continue;
        }
        let keys = declared
            .get(&path)
            .ok_or_else(|| format!("{rel}: module not loaded by any probe"))?;
        for key in keys {
            if !covered.contains(key) {
                missing.push(format!("{rel}:{}", key.2));
            }
        }
        modules += 1;
        functions += keys.len();
    }
    eprintln!(
        "{modules} syntax modules; {} of {functions} functions reachable; missing: {missing:?}",
        functions - missing.len()
    );
    assert!(
        missing.is_empty(),
        "functions without differential callers: {missing:?}"
    );
    Ok(())
}

/// Adds the functions of `ws` to `declared` and the ones reachable from `entries` to `covered`.
fn trace(
    ws: &zed_driver::LoadedWorkspace,
    entries: &[&str],
    covered: &mut BTreeSet<FnKey>,
    declared: &mut BTreeMap<PathBuf, BTreeSet<FnKey>>,
) -> TestRes {
    let resolved = ws.resolved.as_ref().ok_or("missing resolved workspace")?;
    let mut edges = BTreeMap::<DefId, Vec<DefId>>::new();
    let mut roots = BTreeMap::new();
    let mut keys = BTreeMap::<DefId, FnKey>::new();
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
                keys.insert(def, (u.disk_path.clone(), span.start.0, name.to_owned()));
                if u.id == ws.entry_unit && entries.contains(&name) {
                    roots.insert(name, def);
                }
            }
        }
        for raw in 0..u32::try_from(ast.expr_count())? {
            let expr = ExprId(raw);
            // A punned argument or field (`parse_pat:`) has no expression of its own; the resolver
            // records its target separately.
            let puns: Vec<Option<&Resolution>> = match ast.expr(expr) {
                Some(Expr::Call { args, .. }) => (0..args.len())
                    .filter(|&k| args[k].value.is_none())
                    .map(|k| resolution.call_arg_pun_resolution(expr, k))
                    .collect(),
                Some(Expr::Record(fields)) => (0..fields.len())
                    .filter(|&k| fields[k].value.is_none())
                    .map(|k| resolution.record_field_pun_resolution(expr, k))
                    .collect(),
                _ => Vec::new(),
            };
            let at = ast.expr_span(expr).ok_or("missing expression span")?.start;
            let after = spans.partition_point(|(span, _)| span.start <= at);
            let Some((span, owner)) = spans[..after].last() else {
                continue;
            };
            if at >= span.end {
                continue;
            }
            for res in puns.into_iter().chain([resolution.expr_resolution(expr)]) {
                if let Some(target) = single_target(resolved, res) {
                    edges.entry(*owner).or_default().push(target);
                }
            }
        }
    }
    let mut seen = BTreeSet::<DefId>::new();
    for &entry in entries {
        let mut pending = vec![*roots.get(entry).ok_or(entry)?];
        while let Some(def) = pending.pop() {
            if seen.insert(def)
                && let Some(children) = edges.get(&def)
            {
                pending.extend(children);
            }
        }
    }
    for (def, key) in keys {
        if seen.contains(&def) {
            covered.insert(key.clone());
        }
        declared.entry(key.0.clone()).or_default().insert(key);
    }
    Ok(())
}

/// The function a resolution names, if it names exactly one. Imports, type references, name
/// collisions and multi-candidate overloads alone cannot introduce an edge.
fn single_target(
    resolved: &zed_resolve::ResolvedWorkspace,
    res: Option<&Resolution>,
) -> Option<DefId> {
    match res? {
        Resolution::Single(target) => Some(*target),
        Resolution::Ufcs { candidates, .. } => {
            let set: Vec<&DefId> = resolved
                .overload_candidates(*candidates)
                .into_iter()
                .collect();
            match set.as_slice() {
                [only] => Some(**only),
                _ => None,
            }
        }
        _ => None,
    }
}
