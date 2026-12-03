//! Canonical `O(|G|)` binder selection and mutual-SCC `where { ... }` formatting
//! helpers for [`crate::print`].

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};

use crate::arena::{TypeArena, TypeId};
use crate::print_doc::{PREC_MU, TyDoc};

/// Per-traversal binder state shared across singleton and mutual-SCC `Mu` printing.
#[derive(Default)]
pub(crate) struct MuPrintCtx {
    pub binders: Vec<String>,
    pub active_binders: FastHashSet<String>,
}

/// Chooses a deterministic, non-shadowing binder name from an optional symbol hint.
pub(crate) fn choose_mu_binder_name(
    interner: &Interner,
    hint: Option<SymId>,
    depth: usize,
    active: &FastHashSet<String>,
) -> String {
    let base = hint
        .and_then(|sym| interner.resolve(sym))
        .map_or_else(|| format!("X{depth}"), str::to_owned);
    if !active.contains(&base) {
        return base;
    }
    let mut suffix = 1usize;
    loop {
        let cand = format!("{base}_{suffix}");
        if !active.contains(&cand) {
            return cand;
        }
        suffix += 1;
    }
}

/// Prepares `O(|G|)` iterative printing for a graph-backed mutual SCC member.
///
/// Because each SCC equation references peer members strictly through local
/// `MuVar(0..m)` indices and external dependencies strictly in acyclic
/// topological order, each equation body is visited once in `O(|G|)`.
pub(crate) fn enter_mu_group(
    arena: &TypeArena,
    interner: &Interner,
    gid: u32,
    member_idx: u32,
    ctx: &mut MuPrintCtx,
) -> Option<(String, Vec<String>, Vec<TypeId>)> {
    let idx = member_idx as usize;
    let group = arena.mu_group_data(gid)?;
    let m = group.eqs.len();
    let base_depth = ctx.binders.len();
    let mut names = Vec::with_capacity(m);
    for (i, &(hint, _)) in group.eqs.iter().enumerate() {
        let chosen = choose_mu_binder_name(interner, hint, base_depth + i, &ctx.active_binders);
        ctx.active_binders.insert(chosen.clone());
        names.push(chosen);
    }
    // Push in reverse so `MuVar(0)` resolves to `names[0]` at the top of `binders`,
    // `MuVar(j)` resolves to `names[j]`, and nested `Mu`s shift cleanly above them.
    for name in names.iter().rev() {
        ctx.binders.push(name.clone());
    }

    let entry_name = names[idx].clone();
    let mut peer_names = Vec::with_capacity(m.saturating_sub(1));
    let mut bodies = Vec::with_capacity(m);
    bodies.push(group.eqs[idx].1);
    for (j, &(_, body)) in group.eqs.iter().enumerate() {
        if j != idx {
            peer_names.push(names[j].clone());
            bodies.push(body);
        }
    }
    Some((entry_name, peer_names, bodies))
}

/// Finishes a mutual SCC `mu <entry>. <entry_body> where { <peer> = <body>, ... }`
/// node, popping its `m` binders cleanly from `ctx`.
pub(crate) fn finish_mu_group(
    entry_name: String,
    peer_names: Vec<String>,
    ctx: &mut MuPrintCtx,
    out: &mut Vec<(TyDoc, u8)>,
) {
    let m = peer_names.len() + 1;
    for _ in 0..m {
        if let Some(popped) = ctx.binders.pop() {
            ctx.active_binders.remove(&popped);
        }
    }
    let start = out.len().saturating_sub(m);
    let mut docs: Vec<TyDoc> = out.drain(start..).map(|(d, _)| d).collect();
    let entry_doc = docs.remove(0);
    let peer_parts: Vec<TyDoc> = peer_names
        .into_iter()
        .zip(docs)
        .map(|(pname, pdoc)| TyDoc::Seq(vec![TyDoc::Text(format!("{pname} = ")), pdoc]))
        .collect();
    let doc = TyDoc::Seq(vec![
        TyDoc::Text(format!("mu {entry_name}. ")),
        entry_doc,
        TyDoc::Text(" where ".to_owned()),
        TyDoc::Group {
            open: "{ ",
            sep: ", ",
            close: " }",
            parts: peer_parts,
        },
    ]);
    out.push((doc, PREC_MU));
}
