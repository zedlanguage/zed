//! Linear-time `O(N + E)` reverse-dependency worklist resolver for first-class
//! function and builtin alias bindings (`PB22 P1-8 (3)`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_hash::{FastHashMap, FastHashSet};
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{Expr, ExprId};

use crate::effects::is_builtin_or_unresolved_callee;

use super::analyze::{CapNodeKey, OrderCapBuilder};
use super::capability::builtin_ambient_capability;
use super::nonblocking::is_blocking_builtin_name;

impl OrderCapBuilder<'_> {
    /// Resolves all collected alias chains (including reverse-declared chains
    /// `a1 = a2; a2 = a3; ...; aN = target`) in strictly linear `O(N + E)` time.
    pub(super) fn resolve_collected_aliases(&mut self) {
        let raw = self.raw_alias_binds.clone();
        let mut dependents: FastHashMap<DefId, Vec<DefId>> = FastHashMap::default();
        let mut fn_seen: FastHashMap<DefId, FastHashSet<u32>> = FastHashMap::default();
        let mut worklist: VecDeque<DefId> = VecDeque::new();
        let mut in_queue: FastHashSet<DefId> = FastHashSet::default();

        for (def_id, value) in raw {
            self.seed_alias_edge(
                def_id,
                value,
                &mut dependents,
                &mut fn_seen,
                &mut worklist,
                &mut in_queue,
            );
        }

        propagate_alias_worklist(
            &dependents,
            &mut self.fn_aliases,
            &mut self.builtin_aliases,
            &mut fn_seen,
            &mut worklist,
            &mut in_queue,
        );
    }

    fn seed_alias_edge(
        &mut self,
        def_id: DefId,
        value: ExprId,
        dependents: &mut FastHashMap<DefId, Vec<DefId>>,
        fn_seen: &mut FastHashMap<DefId, FastHashSet<u32>>,
        worklist: &mut VecDeque<DefId>,
        in_queue: &mut FastHashSet<DefId>,
    ) {
        let Some(expr) = self.ast.expr(value) else {
            return;
        };
        match expr {
            Expr::Lambda { .. } => {
                if let Some(&lnid) = self.node_idx.get(&CapNodeKey::Lambda(value)) {
                    seed_fn_alias(
                        def_id,
                        lnid,
                        &mut self.fn_aliases,
                        fn_seen,
                        worklist,
                        in_queue,
                    );
                }
            }
            Expr::Name(sym) => {
                if let Some(Resolution::Single(target_def)) = self.resolved.expr_resolution(value) {
                    if let Some(&nid) = self.node_idx.get(&CapNodeKey::Def(*target_def))
                        && !self.nodes[nid as usize].is_value_bind
                    {
                        seed_fn_alias(
                            def_id,
                            nid,
                            &mut self.fn_aliases,
                            fn_seen,
                            worklist,
                            in_queue,
                        );
                        return;
                    }
                    dependents.entry(*target_def).or_default().push(def_id);
                }
                if is_builtin_or_unresolved_callee(self.resolved, value)
                    && let Some(name) = self.interner.resolve(*sym)
                    && (is_blocking_builtin_name(name)
                        || builtin_ambient_capability(name).is_some())
                    && self.builtin_aliases.insert(def_id, *sym) != Some(*sym)
                {
                    enqueue_alias(def_id, worklist, in_queue);
                }
            }
            _ => {}
        }
    }
}

fn propagate_alias_worklist(
    dependents: &FastHashMap<DefId, Vec<DefId>>,
    fn_aliases: &mut FastHashMap<DefId, Vec<u32>>,
    builtin_aliases: &mut FastHashMap<DefId, zed_intern::SymId>,
    fn_seen: &mut FastHashMap<DefId, FastHashSet<u32>>,
    worklist: &mut VecDeque<DefId>,
    in_queue: &mut FastHashSet<DefId>,
) {
    while let Some(src) = worklist.pop_front() {
        in_queue.remove(&src);
        let Some(deps) = dependents.get(&src) else {
            continue;
        };
        let src_fns = fn_aliases.get(&src).cloned();
        let src_builtin = builtin_aliases.get(&src).copied();
        for &dst in deps {
            let mut changed = false;
            if let Some(ref fns) = src_fns {
                let seen = fn_seen.entry(dst).or_default();
                let entry = fn_aliases.entry(dst).or_default();
                for &nid in fns {
                    if seen.insert(nid) {
                        entry.push(nid);
                        changed = true;
                    }
                }
            }
            if let Some(bsym) = src_builtin
                && builtin_aliases.insert(dst, bsym) != Some(bsym)
            {
                changed = true;
            }
            if changed {
                enqueue_alias(dst, worklist, in_queue);
            }
        }
    }
}

fn seed_fn_alias(
    def_id: DefId,
    nid: u32,
    fn_aliases: &mut FastHashMap<DefId, Vec<u32>>,
    fn_seen: &mut FastHashMap<DefId, FastHashSet<u32>>,
    worklist: &mut VecDeque<DefId>,
    in_queue: &mut FastHashSet<DefId>,
) {
    if fn_seen.entry(def_id).or_default().insert(nid) {
        fn_aliases.entry(def_id).or_default().push(nid);
        enqueue_alias(def_id, worklist, in_queue);
    }
}

fn enqueue_alias(def_id: DefId, worklist: &mut VecDeque<DefId>, in_queue: &mut FastHashSet<DefId>) {
    if in_queue.insert(def_id) {
        worklist.push_back(def_id);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::VecDeque;

    use zed_hash::{FastHashMap, FastHashSet};
    use zed_intern::Interner;
    use zed_resolve::DefId;

    use super::{enqueue_alias, propagate_alias_worklist, seed_fn_alias};

    #[test]
    fn cyclic_and_diamond_alias_propagation_terminates_without_duplicates() {
        let mut interner = Interner::new();
        let bsym = interner.intern("print");
        let (d0, d1, d2, d3, d4) = (DefId(0), DefId(1), DefId(2), DefId(3), DefId(4));
        let mut dependents: FastHashMap<DefId, Vec<DefId>> = FastHashMap::default();
        // Cycle d0 -> d1 -> d0 and diamond d2 -> d4, d3 -> d4.
        dependents.insert(d0, vec![d1]);
        dependents.insert(d1, vec![d0]);
        dependents.insert(d2, vec![d4]);
        dependents.insert(d3, vec![d4]);

        let mut fn_aliases: FastHashMap<DefId, Vec<u32>> = FastHashMap::default();
        let mut builtin_aliases: FastHashMap<DefId, zed_intern::SymId> = FastHashMap::default();
        let mut fn_seen: FastHashMap<DefId, FastHashSet<u32>> = FastHashMap::default();
        let mut worklist = VecDeque::new();
        let mut in_queue = FastHashSet::default();

        // Seeding the same (def_id, nid) twice and enqueuing twice must deduplicate.
        seed_fn_alias(
            d0,
            7,
            &mut fn_aliases,
            &mut fn_seen,
            &mut worklist,
            &mut in_queue,
        );
        seed_fn_alias(
            d0,
            7,
            &mut fn_aliases,
            &mut fn_seen,
            &mut worklist,
            &mut in_queue,
        );
        builtin_aliases.insert(d0, bsym);
        enqueue_alias(d0, &mut worklist, &mut in_queue);
        seed_fn_alias(
            d2,
            9,
            &mut fn_aliases,
            &mut fn_seen,
            &mut worklist,
            &mut in_queue,
        );
        seed_fn_alias(
            d3,
            9,
            &mut fn_aliases,
            &mut fn_seen,
            &mut worklist,
            &mut in_queue,
        );

        propagate_alias_worklist(
            &dependents,
            &mut fn_aliases,
            &mut builtin_aliases,
            &mut fn_seen,
            &mut worklist,
            &mut in_queue,
        );

        assert_eq!(fn_aliases.get(&d0).map(Vec::as_slice), Some(&[7][..]));
        assert_eq!(fn_aliases.get(&d1).map(Vec::as_slice), Some(&[7][..]));
        assert_eq!(builtin_aliases.get(&d1).copied(), Some(bsym));
        assert_eq!(fn_aliases.get(&d4).map(Vec::as_slice), Some(&[9][..]));
    }
}
