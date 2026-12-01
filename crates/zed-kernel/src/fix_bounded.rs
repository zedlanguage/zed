//! Canonical bounded-capacity replay for definedness `fix` cones.
//!
//! When a demanded definedness-`fix` cone pushes more writes to a bounded output
//! port than the port's remaining capacity, replaying the cone in canonical
//! key order with live capacity reservations guarantees both:
//! 1. Every `#ok` acknowledgement corresponds to an entry actually committed.
//! 2. Values and committed `PortEntry` traces are identical across `Pull`,
//!    `Rounds`, and `Chaotic` schedules.

use std::collections::BTreeMap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::fix::DefinednessSpec;
use crate::fix_tx::AttemptResult;
use crate::keypath::{KeyPath, OriginKind};
use crate::port::BufferedPush;
use crate::value::{FamilyId, Value};

impl EvalSession<'_, '_> {
    pub(crate) fn finalize_definedness_cone(
        &mut self,
        fix_id: FamilyId,
        spec: DefinednessSpec,
        target_key: &Value,
        cone_journal_mark: usize,
        mut committed_ports: Vec<(Value, Vec<BufferedPush>)>,
    ) -> Result<(), EvalBreak> {
        let record_prov = self.provenance.is_some();
        let (prov_keys, ordered_pushes) = if self.needs_bounded_capacity_replay(&committed_ports) {
            self.rollback_cache_journal(cone_journal_mark);
            self.tx_journal_depth = self.tx_journal_depth.saturating_sub(1);
            if self.tx_journal_depth == 0 {
                self.cache_journal.clear();
            }
            self.run_definedness_bounded_canonical(fix_id, spec, target_key.clone())?
        } else {
            self.tx_journal_depth = self.tx_journal_depth.saturating_sub(1);
            if self.tx_journal_depth == 0 {
                self.cache_journal.clear();
            }
            committed_ports.sort_by(|(ka, _), (kb, _)| self.cmp_keys(ka, kb));
            let mut pushes_out = Vec::new();
            let mut keys_out = Vec::new();
            for (key, mut pushes) in committed_ports {
                if record_prov {
                    keys_out.push(key);
                }
                pushes_out.append(&mut pushes);
            }
            (keys_out, pushes_out)
        };
        self.ports.apply_committed(ordered_pushes, self.atoms)?;
        if record_prov {
            for key in prov_keys {
                if let Some(val) = self.lookup_defined_entry(fix_id, &key) {
                    self.record_entry_provenance(
                        spec.step,
                        KeyPath::from_value(&key),
                        Vec::new(),
                        OriginKind::FixEntry,
                        &val,
                    );
                }
            }
        }
        Ok(())
    }

    /// Returns `true` when `committed_ports` attempts to commit more writes to
    /// any bounded port than that port's remaining capacity.
    pub(crate) fn needs_bounded_capacity_replay(
        &self,
        committed_ports: &[(Value, Vec<BufferedPush>)],
    ) -> bool {
        let mut totals: BTreeMap<SymId, usize> = BTreeMap::new();
        for (_, pushes) in committed_ports {
            for push in pushes {
                *totals.entry(push.port).or_insert(0) += 1;
            }
        }
        totals.into_iter().any(|(port, count)| {
            self.ports
                .remaining_capacity(port)
                .is_some_and(|rem| count > rem)
        })
    }

    /// Re-evaluates the demanded cone for `target` in canonical key order while
    /// holding an outer port transaction so each committed key retains its
    /// capacity reservation against all canonically-later keys.
    pub(crate) fn run_definedness_bounded_canonical(
        &mut self,
        fix_id: FamilyId,
        spec: DefinednessSpec,
        target: Value,
    ) -> Result<(Vec<Value>, Vec<BufferedPush>), EvalBreak> {
        let outer_tx = self.ports.begin_tx();
        let res = self.run_bounded_canonical_loop(fix_id, spec, target);
        match res {
            Ok(keys) => {
                let pushes = self.ports.take_tx(outer_tx);
                Ok((keys, pushes))
            }
            Err(err) => {
                self.ports.rollback_tx(outer_tx);
                Err(err)
            }
        }
    }

    fn run_bounded_canonical_loop(
        &mut self,
        fix_id: FamilyId,
        spec: DefinednessSpec,
        target: Value,
    ) -> Result<Vec<Value>, EvalBreak> {
        let mut cone: FastHashSet<Value> = FastHashSet::default();
        let mut waiters: FastHashMap<Value, Vec<Value>> = FastHashMap::default();
        let mut remaining: FastHashMap<Value, usize> = FastHashMap::default();
        let mut in_ready: FastHashSet<Value> = FastHashSet::default();
        let mut ready: Vec<Value> = vec![target.clone()];
        let mut committed_keys: Vec<Value> = Vec::new();
        cone.insert(target.clone());
        in_ready.insert(target);

        while !ready.is_empty() {
            let best_idx = self.pick_canonical_min_idx(&ready);
            let key = ready.swap_remove(best_idx);
            in_ready.remove(&key);
            match self.attempt_definedness_key(fix_id, spec, &key)? {
                AttemptResult::Defined(val, pushes) => {
                    if !pushes.is_empty() {
                        self.ports
                            .apply_committed(pushes, self.atoms)
                            .map_err(EvalBreak::Err)?;
                    }
                    self.insert_defined_entry(fix_id, key.clone(), val);
                    committed_keys.push(key.clone());
                    cone.remove(&key);
                    remaining.remove(&key);
                    if let Some(woken) = waiters.remove(&key) {
                        for waiter in woken {
                            if let Some(rem) = remaining.get_mut(&waiter) {
                                *rem = rem.saturating_sub(1);
                                if *rem == 0
                                    && cone.contains(&waiter)
                                    && in_ready.insert(waiter.clone())
                                {
                                    ready.push(waiter);
                                }
                            }
                        }
                    }
                }
                AttemptResult::Deferred(deps) => {
                    let mut uniq = Vec::new();
                    let mut seen = FastHashSet::default();
                    for dep in deps {
                        if self.lookup_defined_entry(fix_id, &dep).is_none()
                            && seen.insert(dep.clone())
                        {
                            uniq.push(dep);
                        }
                    }
                    remaining.insert(key.clone(), uniq.len());
                    for dep in uniq {
                        waiters.entry(dep.clone()).or_default().push(key.clone());
                        if cone.insert(dep.clone()) && in_ready.insert(dep.clone()) {
                            ready.push(dep);
                        }
                    }
                }
            }
        }

        if !cone.is_empty() {
            let mut keys: Vec<Value> = cone.into_iter().collect();
            self.sort_keys(&mut keys);
            return Err(KernelError::UndefinedCycle { keys }.into());
        }
        Ok(committed_keys)
    }

    fn pick_canonical_min_idx(&self, ready: &[Value]) -> usize {
        let mut best = 0usize;
        for idx in 1..ready.len() {
            if self.cmp_keys(&ready[idx], &ready[best]).is_lt() {
                best = idx;
            }
        }
        best
    }
}
