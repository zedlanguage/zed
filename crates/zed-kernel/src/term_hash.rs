//! Iterative, alpha-invariant, arena-layout-independent structural hashing
//! for kernel [`TermId`] static provenance addresses.

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};

use crate::keypath_hash::hash_value_iter_opt;
use crate::term::{Pattern, TermArena, TermId};
use crate::term_hash_nodes::enter_term_hash;

pub(crate) fn hash_sym(h: &mut Hasher, sym: SymId, interner: Option<&Interner>) {
    if let Some(i) = interner {
        h.write_tag(1);
        h.write_str(i.resolve_or_empty(sym));
    } else {
        h.write_tag(0);
        h.write_u32(sym.0);
    }
}

pub(crate) fn hash_pattern_iter(h: &mut Hasher, root: &Pattern, interner: Option<&Interner>) {
    let mut stack = vec![root];
    while let Some(pat) = stack.pop() {
        match pat {
            Pattern::Wildcard => h.write_tag(0),
            Pattern::Bind(_) => h.write_tag(1),
            Pattern::Lit(v) => {
                h.write_tag(2);
                hash_value_iter_opt(h, v, interner);
            }
            Pattern::Atom { name, payload } => {
                h.write_tag(3);
                hash_sym(h, *name, interner);
                h.write_u64(payload.len() as u64);
                for p in payload.iter().rev() {
                    stack.push(p);
                }
            }
            Pattern::AnyAtom(bind) => {
                h.write_tag(4);
                h.write_bool(bind.is_some());
            }
            Pattern::Tuple(elems) => {
                h.write_tag(5);
                h.write_u64(elems.len() as u64);
                for p in elems.iter().rev() {
                    stack.push(p);
                }
            }
        }
    }
}

pub(crate) enum TermWork {
    Enter(TermId),
    PushBind(SymId),
    PopBinds(usize),
    Finish {
        tid: TermId,
        header: Digest,
        child_count: usize,
        entry_depth: usize,
    },
}

/// Derives an alpha-invariant, arena-layout-independent static node digest
/// for `tid` anchored beneath `root_addr`.
#[must_use]
pub fn term_node_digest(arena: &TermArena, tid: TermId, root_addr: Digest) -> Digest {
    term_node_digest_with_interner(arena, tid, root_addr, None)
}

/// Derives an alpha-invariant, arena-layout-independent static node digest
/// using optional UTF-8 symbol resolution for free variables and atoms.
#[must_use]
pub fn term_node_digest_with_interner(
    arena: &TermArena,
    tid: TermId,
    root_addr: Digest,
    interner: Option<&Interner>,
) -> Digest {
    let mut binders: Vec<SymId> = Vec::new();
    let mut closed_cache: FastHashMap<TermId, Digest> = FastHashMap::default();
    let mut work: Vec<TermWork> = vec![TermWork::Enter(tid)];
    let mut results: Vec<(Digest, usize)> = Vec::new();

    while let Some(task) = work.pop() {
        match task {
            TermWork::PushBind(sym) => binders.push(sym),
            TermWork::PopBinds(n) => {
                let keep = binders.len().saturating_sub(n);
                binders.truncate(keep);
            }
            TermWork::Enter(cur) => {
                if let Some(&cached) = closed_cache.get(&cur) {
                    results.push((cached, usize::MAX));
                    continue;
                }
                enter_term_hash(arena, cur, interner, &binders, &mut work, &mut results);
            }
            TermWork::Finish {
                tid: cur,
                header,
                child_count,
                entry_depth,
            } => {
                let start = results.len().saturating_sub(child_count);
                let mut h = Hasher::new(Domain::Value);
                h.write_tag(0xA5);
                h.write_digest(header);
                h.write_u64(child_count as u64);
                let mut min_pos = usize::MAX;
                for (cd, pos) in results.drain(start..) {
                    h.write_digest(cd);
                    if pos < min_pos {
                        min_pos = pos;
                    }
                }
                let digest = h.finish();
                if min_pos >= entry_depth {
                    closed_cache.insert(cur, digest);
                    results.push((digest, usize::MAX));
                } else {
                    results.push((digest, min_pos));
                }
            }
        }
    }

    let body_digest = match results.pop() {
        Some((d, _)) => d,
        None => Hasher::new(Domain::Value).finish(),
    };
    let mut final_h = Hasher::new(Domain::Value);
    final_h.write_tag(0xA4);
    final_h.write_digest(root_addr);
    final_h.write_digest(body_digest);
    final_h.finish()
}
