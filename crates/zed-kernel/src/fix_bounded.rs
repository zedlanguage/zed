//! Canonical bounded-capacity replay for definedness `fix` cones.
//!
//! When a demanded definedness-`fix` cone pushes more writes to a bounded output
//! port than the port's remaining capacity, replaying the cone in canonical
//! key order with live capacity reservations guarantees both:
//! 1. Every `#ok` acknowledgement corresponds to an entry actually committed.
//! 2. Values and committed `PortEntry` traces are identical across `Pull`,
//!    `Rounds`, and `Chaotic` schedules.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::fix::DefinednessSpec;
use crate::fix_tx::AttemptResult;
use crate::keypath::{KeyPath, OriginKind};
use crate::port::BufferedPush;
use crate::value::{FamilyId, Value};
use crate::value_ord::canonical_value_cmp;

struct CanonKey<'i> {
    key: Value,
    interner: Option<&'i Interner>,
}

impl Ord for CanonKey<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.interner {
            Some(i) => {
                canonical_value_cmp(&self.key, &other.key, i).then_with(|| self.key.cmp(&other.key))
            }
            None => self.key.cmp(&other.key),
        }
    }
}

impl PartialOrd for CanonKey<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for CanonKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for CanonKey<'_> {}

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
        let interner = self.interner;
        let mut cone: FastHashSet<Value> = FastHashSet::default();
        let mut waiters: FastHashMap<Value, Vec<Value>> = FastHashMap::default();
        let mut remaining: FastHashMap<Value, usize> = FastHashMap::default();
        let mut ready: BTreeSet<CanonKey<'_>> = BTreeSet::new();
        let mut committed_keys: Vec<Value> = Vec::new();
        cone.insert(target.clone());
        ready.insert(CanonKey {
            key: target,
            interner,
        });

        while let Some(CanonKey { key, .. }) = ready.pop_first() {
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
                                if *rem == 0 && cone.contains(&waiter) {
                                    ready.insert(CanonKey {
                                        key: waiter,
                                        interner,
                                    });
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
                        if cone.insert(dep.clone()) {
                            ready.insert(CanonKey { key: dep, interner });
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
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use zed_intern::{Interner, SymId};
    use zed_num::Int;

    use super::CanonKey;
    use crate::value::Value;

    #[test]
    fn canon_key_ordering_and_eq_consistent_with_and_without_interner() {
        let mut interner = Interner::new();
        let sym_b = interner.intern("beta");
        let sym_a = interner.intern("alpha");
        let ka = CanonKey {
            key: Value::atom(sym_a),
            interner: Some(&interner),
        };
        let kb = CanonKey {
            key: Value::atom(sym_b),
            interner: Some(&interner),
        };
        assert_eq!(ka.partial_cmp(&kb), Some(Ordering::Less));
        assert_eq!(kb.partial_cmp(&ka), Some(Ordering::Greater));
        assert!(ka == ka);
        assert!(ka != kb);

        // Distinct uninterned symbols tie-break by Value::cmp so Eq matches Value::Eq.
        let u1 = CanonKey {
            key: Value::atom(SymId(9001)),
            interner: Some(&interner),
        };
        let u2 = CanonKey {
            key: Value::atom(SymId(9002)),
            interner: Some(&interner),
        };
        assert_eq!(u1.partial_cmp(&u2), Some(Ordering::Less));
        assert!(u1 != u2);

        let n1 = CanonKey {
            key: Value::Int(Int::from(1)),
            interner: None,
        };
        let n2 = CanonKey {
            key: Value::Int(Int::from(2)),
            interner: None,
        };
        assert_eq!(n1.partial_cmp(&n2), Some(Ordering::Less));
        assert!(n1 != n2);
        assert!(n1 == n1);
    }
}
