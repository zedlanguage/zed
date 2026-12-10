//! Canonical `O(|G|)` binder selection and mutual-SCC `where { ... }` formatting
//! helpers for [`crate::print`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};

use crate::arena::{TypeArena, TypeId};
use crate::print_doc::{PREC_MU, TyDoc};

/// Per-traversal binder state shared across singleton and mutual-SCC `Mu` printing.
#[derive(Default)]
pub(crate) struct MuPrintCtx {
    pub binders: Vec<String>,
    pub active_binders: FastHashSet<String>,
    next_suffix: FastHashMap<String, usize>,
    suffix_undo: Vec<Vec<(String, Option<usize>)>>,
}

impl MuPrintCtx {
    /// Pushes one non-shadowing binder for a singleton `TypeNode::Mu` in
    /// amortized `O(1)` time (avoiding `O(N^2)` suffix probing across deeply
    /// nested `Mu`s sharing the same display hint).
    pub(crate) fn push_single_binder(
        &mut self,
        interner: &Interner,
        hint: Option<SymId>,
    ) -> String {
        let depth = self.binders.len();
        let mut undo = Vec::new();
        let chosen = choose_mu_binder_name_indexed(interner, hint, depth, self, &mut undo);
        self.active_binders.insert(chosen.clone());
        self.binders.push(chosen.clone());
        self.suffix_undo.push(undo);
        chosen
    }

    /// Pops one singleton `TypeNode::Mu` binder and restores suffix-counter state.
    pub(crate) fn pop_single_binder(&mut self) {
        if let Some(popped) = self.binders.pop() {
            self.active_binders.remove(&popped);
        }
        self.restore_suffix_undo();
    }

    fn restore_suffix_undo(&mut self) {
        if let Some(frame) = self.suffix_undo.pop() {
            for (base, prev) in frame.into_iter().rev() {
                match prev {
                    Some(v) => {
                        self.next_suffix.insert(base, v);
                    }
                    None => {
                        self.next_suffix.remove(&base);
                    }
                }
            }
        }
    }
}

/// Amortized `O(1)` non-shadowing binder name chooser: tracks the next free
/// suffix per repeated base name in `ctx.next_suffix` and records undo entries
/// so sibling scopes restore counter state exactly.
fn choose_mu_binder_name_indexed(
    interner: &Interner,
    hint: Option<SymId>,
    depth: usize,
    ctx: &mut MuPrintCtx,
    undo: &mut Vec<(String, Option<usize>)>,
) -> String {
    let base = hint
        .and_then(|sym| interner.resolve(sym))
        .map_or_else(|| format!("X{depth}"), str::to_owned);
    if !ctx.active_binders.contains(&base) {
        return base;
    }
    let mut suffix = ctx.next_suffix.get(&base).copied().unwrap_or(1);
    loop {
        let cand = format!("{base}_{suffix}");
        suffix += 1;
        if !ctx.active_binders.contains(&cand) {
            let prev = ctx.next_suffix.insert(base.clone(), suffix);
            undo.push((base, prev));
            return cand;
        }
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
    let mut undo = Vec::new();
    for (i, &(hint, _)) in group.eqs.iter().enumerate() {
        let chosen = choose_mu_binder_name_indexed(interner, hint, base_depth + i, ctx, &mut undo);
        ctx.active_binders.insert(chosen.clone());
        names.push(chosen);
    }
    ctx.suffix_undo.push(undo);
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
    ctx.restore_suffix_undo();
    let start = out.len().saturating_sub(m);
    let mut docs = out.drain(start..).map(|(d, _)| d);
    let entry_doc = match docs.next() {
        Some(doc) => doc,
        None => TyDoc::Text("<invalid-type>".to_owned()),
    };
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
