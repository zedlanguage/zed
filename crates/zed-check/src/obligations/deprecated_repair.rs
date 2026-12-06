//! Strictly `O(V + E)` `@deprecated(use: ...)` declaration table, lexical
//! capture-safe repair construction, and single-pass module verification
//! (`design/04-07 §1.1 & §4.3`).

#![forbid(unsafe_code)]

use zed_diag::{RepairOption, RepairSafety};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BindTarget, Decl, DeclId, Expr, Pat, PatId};
use zed_syntax::parse_module;

use super::call_loc_hash::{peel_annots, sym_str};
use super::model::DeprecatedSite;

#[derive(Clone)]
pub(super) struct DeprecatedDeclInfo {
    pub(super) decl_span: Span,
    pub(super) replacement: Option<String>,
}

/// Builds a candidate `BehaviorPreserving` repair in `O(1)` without per-site re-parsing.
///
/// Rejects any replacement whose identifier is lexically shadowed in scope
/// (`is_rep_shadowed == true`) to prevent silent variable capture.
pub(super) fn build_site_candidate(
    callee: SymId,
    info: &DeprecatedDeclInfo,
    span: Span,
    is_punned_arg: bool,
    is_rep_shadowed: bool,
    source: Option<&str>,
    interner: &Interner,
) -> DeprecatedSite {
    let callee_name = interner.resolve(callee).unwrap_or("_");
    let repair = if is_rep_shadowed {
        None
    } else {
        info.replacement.as_ref().and_then(|rep| {
            let src = source?;
            let text = if is_punned_arg {
                format!("{callee_name}: {rep}")
            } else {
                let slice = src.get(span.start.as_usize()..span.end.as_usize())?;
                if slice != callee_name {
                    return None;
                }
                rep.clone()
            };
            Some(
                RepairOption::single(
                    span,
                    text,
                    format!("replace deprecated `{callee_name}` with `{rep}`"),
                )
                .with_safety(RepairSafety::BehaviorPreserving),
            )
        })
    };

    DeprecatedSite {
        callee,
        replacement: info.replacement.clone(),
        span,
        decl_span: info.decl_span,
        repair,
    }
}

/// Verifies ALL candidate repairs across the unit in at most ONE single `O(V + E)`
/// combined edit-apply + `parse_module` pass (eliminating `O(N^2)` per-site parsing).
pub(super) fn verify_repairs_batch_once(sites: &mut [DeprecatedSite], source: Option<&str>) {
    let Some(src) = source else {
        return;
    };
    let mut edits: Vec<(usize, usize, usize, String)> = Vec::new();
    for (idx, site) in sites.iter().enumerate() {
        if let Some(rep) = &site.repair
            && rep.edits.len() == 1
        {
            let e = &rep.edits[0];
            let s = e.span.start.as_usize();
            let en = e.span.end.as_usize();
            if s <= en && en <= src.len() {
                edits.push((s, en, idx, e.replacement.clone()));
            }
        }
    }
    if edits.is_empty() {
        return;
    }
    edits.sort_unstable_by_key(|&(s, en, _, _)| (s, en));
    // Verify edits are strictly non-overlapping and build the combined patched file in O(|src|).
    let mut patched = String::with_capacity(src.len() + edits.len() * 8);
    let mut cursor = 0usize;
    let mut file_id = None;
    let mut drop_idxs: Vec<usize> = Vec::new();
    for &(s, en, idx, ref repl) in &edits {
        if s < cursor {
            drop_idxs.push(idx);
            continue;
        }
        if file_id.is_none() {
            file_id = Some(sites[idx].span.file);
        }
        patched.push_str(&src[cursor..s]);
        patched.push_str(repl);
        cursor = en;
    }
    for idx in drop_idxs {
        sites[idx].repair = None;
    }
    patched.push_str(&src[cursor..]);

    if let Some(fid) = file_id {
        let mut tmp_interner = Interner::new();
        let reparsed = parse_module(fid, &patched, &mut tmp_interner);
        if !reparsed.errors.is_empty() {
            for site in sites.iter_mut() {
                site.repair = None;
            }
        }
    }
}

pub(super) fn collect_deprecated_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> FastHashMap<SymId, DeprecatedDeclInfo> {
    let mut fn_arities: FastHashMap<String, usize> = FastHashMap::default();
    for &did in top_decls {
        let (_, inner) = peel_annots(ast, did);
        if let Some(Decl::Function { name, params, .. } | Decl::Method { name, params, .. }) =
            ast.decl(inner)
        {
            fn_arities.insert(sym_str(interner, *name).to_owned(), params.len());
        }
    }

    let mut out = FastHashMap::default();
    for &did in top_decls {
        let (annots, inner) = peel_annots(ast, did);
        let Some(dep_annot) = annots
            .iter()
            .find(|a| sym_str(interner, a.name) == "deprecated")
        else {
            continue;
        };
        let (decl_sym, decl_arity) = match ast.decl(inner) {
            Some(Decl::Function { name, params, .. } | Decl::Method { name, params, .. }) => {
                (*name, Some(params.len()))
            }
            Some(Decl::Struct { name, .. } | Decl::TypeAlias { name, .. }) => (*name, None),
            Some(Decl::Bind { targets, .. }) => {
                let Some(BindTarget::Name(sym)) = targets.first() else {
                    continue;
                };
                (*sym, None)
            }
            _ => continue,
        };
        let decl_name = sym_str(interner, decl_sym);
        let valid_rep = extract_use_replacement(ast, dep_annot, interner).filter(|rep| {
            is_valid_zed_ident(rep)
                && rep != decl_name
                && match (decl_arity, fn_arities.get(rep)) {
                    (Some(a), Some(&b)) => a == b,
                    _ => true,
                }
        });
        out.insert(
            decl_sym,
            DeprecatedDeclInfo {
                decl_span: dep_annot.span,
                replacement: valid_rep,
            },
        );
    }
    out
}

fn extract_use_replacement(ast: &AstArena, annot: &Annot, interner: &Interner) -> Option<String> {
    for arg in &annot.args {
        if let Some(label) = arg.label
            && sym_str(interner, label) == "use"
            && let Some(val_id) = arg.value
        {
            return match ast.expr(val_id) {
                Some(Expr::String(sym)) => Some(unquote(sym_str(interner, *sym))),
                Some(Expr::Name(sym)) => Some(sym_str(interner, *sym).to_owned()),
                _ => None,
            };
        }
    }
    None
}

fn unquote(raw: &str) -> String {
    raw.strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(raw)
        .to_owned()
}

fn is_valid_zed_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return false;
    }
    !matches!(
        s,
        "if" | "else"
            | "match"
            | "for"
            | "in"
            | "loop"
            | "while"
            | "until"
            | "break"
            | "return"
            | "struct"
            | "type"
            | "import"
            | "local"
            | "true"
            | "false"
            | "this"
            | "with"
            | "where"
            | "law"
    )
}

/// Strictly iterative collector of all variable names bound by pattern `root`.
pub(super) fn collect_pat_binders(ast: &AstArena, root: PatId) -> Vec<SymId> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym) => out.push(*sym),
            Pat::Is {
                binder: Some(sym), ..
            } => out.push(*sym),
            Pat::Tuple(ps) | Pat::Or(ps) => stack.extend(ps.iter().copied()),
            Pat::Atom {
                fields, positional, ..
            } => {
                stack.extend(positional.iter().copied());
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        out.push(f.name);
                    }
                }
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        out.push(f.name);
                    }
                }
            }
            Pat::List { items, rest } => {
                stack.extend(items.iter().copied());
                if let Some(r) = rest {
                    out.push(*r);
                }
            }
            _ => {}
        }
    }
    out
}
