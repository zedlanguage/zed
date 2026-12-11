//! Arena-indexed immutable closure capture environments (`EnvId`, `SlotSetId`,
//! `ClosureBinding`, lazy `SubstClosureEnv`, `PathClosureEnv`, and
//! `ClosureEnvArena`) with strictly iterative post-order DAG projection,
//! exclusion filtering, and `O(1)` handle sharing (`R6-R9-U4`).

#![forbid(unsafe_code)]

use std::hash::BuildHasher;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use super::closure_env_map::merge_one_binding;
use super::outer_calls::instantiate_slot_id;
use super::path_map::IndexedPathMap;
use super::sink_unresolved::MappedArgSlot;

/// Compact `Copy` handle into [`ClosureEnvArena`] (`EnvId::EMPTY == EnvId(0)`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct EnvId(pub(super) u32);

impl EnvId {
    pub(super) const EMPTY: Self = Self(0);

    #[inline]
    pub(super) const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

/// Compact `Copy` handle to an immutable mapped argument-slot slice in
/// [`ClosureEnvArena`] (`SlotSetId::EMPTY == SlotSetId(0)`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct SlotSetId(pub(super) u32);

impl SlotSetId {
    pub(super) const EMPTY: Self = Self(0);
}

/// Single captured-owner binding (`owner_nid` -> arena `SlotSetId`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ClosureBinding {
    pub(super) owner: u32,
    pub(super) slots: SlotSetId,
    pub(super) has_params: bool,
}

/// Lazy explicit-substitution closure environment frame (`O(1)` creation so
/// multi-hop wrapper chains and nested `wrap^n` closures stay strictly `O(N)`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct SubstClosureEnv {
    pub(super) inner: EnvId,
    pub(super) args: SlotSetId,
}

/// Field-sensitive closure capture environment stored in [`ClosureEnvArena`].
#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub(super) struct PathClosureEnv {
    pub(super) direct: Vec<ClosureBinding>,
    pub(super) fields: IndexedPathMap<ClosureBinding>,
    pub(super) substs: Vec<SubstClosureEnv>,
    pub(super) has_params: bool,
    pub(super) collapsed: bool,
}

impl PathClosureEnv {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.direct.is_empty() && self.fields.is_empty() && self.substs.is_empty()
    }

    pub(super) fn merge_from(&mut self, arena: &mut ClosureEnvArena, other: &Self) -> bool {
        if other.is_empty() {
            return false;
        }
        let mut changed = false;
        for &b in &other.direct {
            changed |= merge_one_binding(arena, &mut self.direct, b);
        }
        changed |= self.fields.merge_entries(&other.fields);
        for &sc in &other.substs {
            if !self.substs.contains(&sc) {
                self.substs.push(sc);
                changed = true;
            }
        }
        if other.collapsed && !self.collapsed {
            self.collapsed = true;
            changed = true;
        }
        self.has_params |= other.has_params;
        changed
    }

    pub(super) fn attach_under_path_id(
        &mut self,
        arena: &mut ClosureEnvArena,
        prefix: &[SymId],
        child_id: EnvId,
    ) -> bool {
        if child_id.is_empty() {
            return false;
        }
        let prefixed = arena.prefix_env(child_id, prefix);
        if prefixed.is_empty() {
            return false;
        }
        let snap = arena.env(prefixed).clone();
        self.merge_from(arena, &snap)
    }
}

/// Hash-consed arena storing immutable [`PathClosureEnv`] DAG nodes and mapped
/// argument slot slices addressed by canonical `Copy` [`EnvId`] / [`SlotSetId`]
/// handles (`a == b` iff structurally identical).
pub(super) struct ClosureEnvArena {
    envs: Vec<PathClosureEnv>,
    slots: Vec<Vec<MappedArgSlot>>,
    env_buckets: FastHashMap<u64, Vec<EnvId>>,
    slot_buckets: FastHashMap<u64, Vec<SlotSetId>>,
}

impl ClosureEnvArena {
    pub(super) fn new() -> Self {
        Self {
            envs: vec![PathClosureEnv::default()],
            slots: vec![Vec::new()],
            env_buckets: FastHashMap::default(),
            slot_buckets: FastHashMap::default(),
        }
    }

    #[inline]
    pub(super) fn env(&self, id: EnvId) -> &PathClosureEnv {
        &self.envs[id.0 as usize]
    }

    #[inline]
    pub(super) fn slots(&self, id: SlotSetId) -> &[MappedArgSlot] {
        &self.slots[id.0 as usize]
    }

    pub(super) fn alloc_slots(&mut self, slots: Vec<MappedArgSlot>) -> SlotSetId {
        if slots.is_empty() {
            return SlotSetId::EMPTY;
        }
        let h = self.slot_buckets.hasher().hash_one(&slots);
        if let Some(bucket) = self.slot_buckets.get(&h) {
            for &cand in bucket {
                if self.slots[cand.0 as usize] == slots {
                    return cand;
                }
            }
        }
        let id = SlotSetId(self.slots.len() as u32);
        self.slots.push(slots);
        self.slot_buckets.entry(h).or_default().push(id);
        id
    }

    pub(super) fn alloc_env(&mut self, env: PathClosureEnv) -> EnvId {
        if env.is_empty() {
            return EnvId::EMPTY;
        }
        let h = self.env_buckets.hasher().hash_one(&env);
        if let Some(bucket) = self.env_buckets.get(&h) {
            for &cand in bucket {
                if self.envs[cand.0 as usize] == env {
                    return cand;
                }
            }
        }
        let id = EnvId(self.envs.len() as u32);
        self.envs.push(env);
        self.env_buckets.entry(h).or_default().push(id);
        id
    }

    pub(super) fn make_binding(&self, owner: u32, slots: SlotSetId) -> ClosureBinding {
        let has_params = self.slots(slots).iter().any(|s| s.has_params(self));
        ClosureBinding {
            owner,
            slots,
            has_params,
        }
    }

    pub(super) fn single_direct(&mut self, owner: u32, slots: SlotSetId) -> EnvId {
        self.single_direct_collapsed(owner, slots, false)
    }

    fn single_direct_collapsed(&mut self, owner: u32, slots: SlotSetId, collapsed: bool) -> EnvId {
        let binding = self.make_binding(owner, slots);
        let has_params = binding.has_params;
        self.alloc_env(PathClosureEnv {
            direct: vec![binding],
            fields: IndexedPathMap::default(),
            substs: Vec::new(),
            has_params,
            collapsed,
        })
    }

    pub(super) fn merge_ids(&mut self, a: EnvId, b: EnvId) -> EnvId {
        if a.is_empty() {
            return b;
        }
        if b.is_empty() || a == b {
            return a;
        }
        let mut merged = self.envs[a.0 as usize].clone();
        let other = self.envs[b.0 as usize].clone();
        if !merged.merge_from(self, &other) {
            return a;
        }
        self.alloc_env(merged)
    }

    pub(super) fn merge_opt(&mut self, dst: &mut Option<EnvId>, src: EnvId) {
        if src.is_empty() {
            return;
        }
        match *dst {
            None => *dst = Some(src),
            Some(existing) => {
                let merged = self.merge_ids(existing, src);
                *dst = (!merged.is_empty()).then_some(merged);
            }
        }
    }

    fn collect_subst_postorder(&self, root: EnvId) -> Vec<EnvId> {
        let mut order = Vec::new();
        let mut seen: FastHashSet<EnvId> = FastHashSet::default();
        let mut stack: Vec<(EnvId, bool)> = vec![(root, false)];
        while let Some((id, ready)) = stack.pop() {
            if ready {
                order.push(id);
                continue;
            }
            if id.is_empty() || !seen.insert(id) {
                continue;
            }
            stack.push((id, true));
            for sc in &self.env(id).substs {
                if !sc.inner.is_empty() && !seen.contains(&sc.inner) {
                    stack.push((sc.inner, false));
                }
            }
        }
        order
    }

    /// Iteratively prefixes all bindings in `root` under `prefix` across any
    /// lazy [`SubstClosureEnv`] DAG (`O(V + E)`).
    pub(super) fn prefix_env(&mut self, root: EnvId, prefix: &[SymId]) -> EnvId {
        if root.is_empty() || prefix.is_empty() {
            return root;
        }
        if self.env(root).substs.is_empty() {
            return self.prefix_one(root, prefix, None);
        }
        let order = self.collect_subst_postorder(root);
        let mut memo: FastHashMap<EnvId, EnvId> = FastHashMap::default();
        for id in order {
            let res = self.prefix_one(id, prefix, Some(&memo));
            memo.insert(id, res);
        }
        memo.get(&root).copied().unwrap_or(EnvId::EMPTY)
    }

    fn prefix_one(
        &mut self,
        env_id: EnvId,
        prefix: &[SymId],
        memo: Option<&FastHashMap<EnvId, EnvId>>,
    ) -> EnvId {
        let snap = self.env(env_id).clone();
        let mut out = PathClosureEnv {
            has_params: snap.has_params,
            ..PathClosureEnv::default()
        };
        if !snap.direct.is_empty() {
            out.fields
                .merge_one_with_collapse(prefix, &snap.direct, snap.collapsed);
        }
        for (sub, bs, sub_c) in snap.fields.iter_with_collapsed() {
            let mut full = Vec::with_capacity(prefix.len() + sub.len());
            full.extend_from_slice(prefix);
            full.extend_from_slice(sub);
            out.fields.merge_one_with_collapse(&full, bs, sub_c);
        }
        if let Some(m) = memo {
            for sc in snap.substs {
                let inner_id = m.get(&sc.inner).copied().unwrap_or(EnvId::EMPTY);
                if !inner_id.is_empty() {
                    let next = SubstClosureEnv {
                        inner: inner_id,
                        args: sc.args,
                    };
                    if !out.substs.contains(&next) {
                        out.substs.push(next);
                    }
                }
            }
        }
        self.alloc_env(out)
    }

    /// Iteratively projects `root` along `path` in `O(|matching|)` via
    /// `IndexedPathMap::for_each_with_first`, returning `root` in `O(1)` when
    /// `path` is empty.
    pub(super) fn project(&mut self, root: EnvId, path: &[SymId]) -> EnvId {
        if root.is_empty() || path.is_empty() {
            return root;
        }
        if self.env(root).substs.is_empty() {
            return self.project_one(root, path, None);
        }
        let order = self.collect_subst_postorder(root);
        let mut memo: FastHashMap<EnvId, EnvId> = FastHashMap::default();
        for id in order {
            let res = self.project_one(id, path, Some(&memo));
            memo.insert(id, res);
        }
        memo.get(&root).copied().unwrap_or(EnvId::EMPTY)
    }

    fn project_one(
        &mut self,
        env_id: EnvId,
        path: &[SymId],
        memo: Option<&FastHashMap<EnvId, EnvId>>,
    ) -> EnvId {
        let first = path[0];
        let src_collapsed = self.env(env_id).collapsed;
        let mut matched_direct: Vec<ClosureBinding> = Vec::new();
        let mut matched_fields: Vec<(Vec<SymId>, Vec<ClosureBinding>, bool)> = Vec::new();
        let mut has_params = false;
        let mut out_collapsed = src_collapsed;
        if src_collapsed {
            for &b in &self.env(env_id).direct {
                has_params |= b.has_params;
                matched_direct.push(b);
            }
        }
        self.env(env_id)
            .fields
            .for_each_with_first_collapsed(first, |p, bs, c| {
                if p == path || (c && path.starts_with(p)) {
                    out_collapsed |= c;
                    for &b in bs {
                        has_params |= b.has_params;
                        matched_direct.push(b);
                    }
                } else if p.starts_with(path) {
                    for &b in bs {
                        has_params |= b.has_params;
                    }
                    matched_fields.push((p[path.len()..].to_vec(), bs.to_vec(), c));
                }
            });
        let substs_src = if memo.is_some() {
            self.env(env_id).substs.clone()
        } else {
            Vec::new()
        };
        let mut out = PathClosureEnv {
            has_params,
            collapsed: out_collapsed,
            ..PathClosureEnv::default()
        };
        for b in matched_direct {
            merge_one_binding(self, &mut out.direct, b);
        }
        for (p, bs, c) in matched_fields {
            out.fields.merge_one_with_collapse(&p, &bs, c);
        }
        if let Some(m) = memo {
            for sc in substs_src {
                let sub_proj = m.get(&sc.inner).copied().unwrap_or(EnvId::EMPTY);
                if !sub_proj.is_empty() {
                    let hp = self.slots(sc.args).iter().any(|s| s.has_params(self));
                    out.has_params |= hp;
                    out.substs.push(SubstClosureEnv {
                        inner: sub_proj,
                        args: sc.args,
                    });
                }
            }
        }
        self.alloc_env(out)
    }

    /// Iteratively removes all field bindings under `excluded` paths from
    /// `root`, returning `root` in `O(1)` when `excluded` is empty.
    pub(super) fn filter_excluded(&mut self, root: EnvId, excluded: &[Vec<SymId>]) -> EnvId {
        if root.is_empty() || excluded.is_empty() {
            return root;
        }
        if self.env(root).substs.is_empty() {
            return self.filter_one(root, excluded, None);
        }
        let order = self.collect_subst_postorder(root);
        let mut memo: FastHashMap<EnvId, EnvId> = FastHashMap::default();
        for id in order {
            let res = self.filter_one(id, excluded, Some(&memo));
            memo.insert(id, res);
        }
        memo.get(&root).copied().unwrap_or(EnvId::EMPTY)
    }

    fn filter_one(
        &mut self,
        env_id: EnvId,
        excluded: &[Vec<SymId>],
        memo: Option<&FastHashMap<EnvId, EnvId>>,
    ) -> EnvId {
        let keep = |p: &[SymId]| {
            !excluded
                .iter()
                .any(|ex| !ex.is_empty() && p.starts_with(ex))
        };
        let env_snap = self.env(env_id).clone();
        let entries: Vec<(Vec<SymId>, Vec<ClosureBinding>, bool)> = env_snap
            .fields
            .into_entries_with_collapsed()
            .into_iter()
            .filter(|(p, _, _)| keep(p))
            .collect();
        let mut substs = Vec::new();
        if let Some(m) = memo {
            for sc in env_snap.substs {
                let kept = m.get(&sc.inner).copied().unwrap_or(EnvId::EMPTY);
                if !kept.is_empty() {
                    substs.push(SubstClosureEnv {
                        inner: kept,
                        args: sc.args,
                    });
                }
            }
        }
        let has_params = env_snap.direct.iter().any(|b| b.has_params)
            || entries
                .iter()
                .any(|(_, bs, _)| bs.iter().any(|b| b.has_params))
            || substs
                .iter()
                .any(|s| self.slots(s.args).iter().any(|sl| sl.has_params(self)));
        self.alloc_env(PathClosureEnv {
            direct: env_snap.direct,
            fields: IndexedPathMap::from_entries_with_collapsed(entries),
            substs,
            has_params,
            collapsed: env_snap.collapsed,
        })
    }

    /// Instantiates a stored callee-return [`EnvId`] against `callee_slots` in
    /// strictly `O(1)` (returns `env_id` unchanged when parameter-free; flat
    /// eager collapse for single flat wrapper forwarders; lazy
    /// [`SubstClosureEnv`] otherwise).
    pub(super) fn instantiate(&mut self, env_id: EnvId, callee_slots: SlotSetId) -> EnvId {
        if env_id.is_empty() || !self.env(env_id).has_params {
            return env_id;
        }
        let is_flat_single = {
            let e = self.env(env_id);
            e.substs.is_empty()
                && e.fields.is_empty()
                && e.direct.len() == 1
                && self
                    .slots(e.direct[0].slots)
                    .iter()
                    .all(|s| s.carried_env.is_none())
        };
        if is_flat_single {
            let collapsed = self.env(env_id).collapsed;
            let b = self.env(env_id).direct[0];
            let base_slots = self.slots(b.slots).to_vec();
            let mapped: Vec<MappedArgSlot> = base_slots
                .iter()
                .map(|s| instantiate_slot_id(self, s, callee_slots))
                .collect();
            let sid = self.alloc_slots(mapped);
            return self.single_direct_collapsed(b.owner, sid, collapsed);
        }
        let has_params = self.slots(callee_slots).iter().any(|s| s.has_params(self));
        self.alloc_env(PathClosureEnv {
            direct: Vec::new(),
            fields: IndexedPathMap::default(),
            substs: vec![SubstClosureEnv {
                inner: env_id,
                args: callee_slots,
            }],
            has_params,
            collapsed: false,
        })
    }
}
