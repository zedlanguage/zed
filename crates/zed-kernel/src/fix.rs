//! Deterministic fixpoint evaluation (`fix`): monotone lattice ascent and
//! definedness partial-map fixpoints under `Pull`, `Rounds`, and `Chaotic`
//! schedules with transactional port buffering.
//!
//! All three definedness schedules use reverse-dependency waiter wakeups and
//! zero-copy round staging (`O((V + E) log V)`), roll back uncommitted `#all`
//! and `log` port pushes on `Stop::Undefined`, and commit completed entries'
//! port pushes in canonical key order so values and port traces are bit-identical
//! across schedules.

use std::collections::{BTreeMap, VecDeque};

use zed_hash::{FastHashMap, FastHashSet, SplitMix64};
use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::LazyFamilyNode;
use crate::keypath::{KeyPath, OriginKind};
use crate::port::{BufferedPush, PureRegionCtx, PureRegionKind};
use crate::term::TermId;
use crate::value::{FamilyId, Value};

/// Evaluation schedule for definedness `fix` regions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixSchedule {
    /// Demand-driven memoized pull over the demanded dependency cone.
    Pull,
    /// Synchronous Jacobi rounds over the demanded cone.
    Rounds,
    /// Deterministic seeded chaotic iteration order over the demanded cone.
    Chaotic {
        /// Seed for `SplitMix64` selection order.
        seed: u64,
    },
}

#[derive(Clone, Debug)]
struct DefinednessSpec {
    self_var: SymId,
    key_var: SymId,
    domain: Option<FamilyId>,
    step: TermId,
    captures: BTreeMap<SymId, Value>,
    schedule: FixSchedule,
}

impl EvalSession<'_, '_> {
    /// Evaluates a monotone join-semilattice fixpoint `x := join(x, step(x))`
    /// iteratively until reaching a stationary iterate.
    pub(crate) fn eval_lattice_fix(
        &mut self,
        self_var: SymId,
        init_val: Value,
        step_term: TermId,
        join_val: Value,
    ) -> Result<EvalOutcome, KernelError> {
        let mut current = init_val;
        loop {
            self.consume_fuel()?;
            self.pure_stack.push(PureRegionCtx {
                kind: PureRegionKind::Fix,
                keypath: Vec::new(),
            });
            let prev = self.env.insert(self_var, current.clone());
            let stepped = self.eval_term_internal(step_term);
            restore_env_binding(&mut self.env, self_var, prev);
            self.pure_stack.pop();

            let next_raw = match stepped? {
                EvalOutcome::Value(v) => v,
                other @ EvalOutcome::UndefinedDep { .. } => return Ok(other),
            };

            let joined =
                match self.apply_value_call(join_val.clone(), vec![current.clone(), next_raw])? {
                    EvalOutcome::Value(v) => v,
                    other @ EvalOutcome::UndefinedDep { .. } => return Ok(other),
                };

            if joined == current {
                return Ok(EvalOutcome::Value(current));
            }
            current = joined;
        }
    }

    /// Resolves `target_key` in a definedness `fix` family using its configured
    /// schedule (`Pull`, `Rounds`, or `Chaotic`), returning either the defined
    /// value, `#outOfBounds`/`#notFound` when outside `domain`, or
    /// [`KernelError::UndefinedCycle`] when progress stalls.
    pub(crate) fn resolve_definedness_key(
        &mut self,
        fix_id: FamilyId,
        target_key: &Value,
    ) -> Result<Value, EvalBreak> {
        let spec = self.read_definedness_spec(fix_id)?;

        // Fast path: already defined.
        if let Some(val) = self.lookup_defined_entry(fix_id, target_key) {
            return Ok(val);
        }

        // Domain membership check before entering the demanded cone.
        if let Some(dom_id) = spec.domain
            && !self.family_contains_key(dom_id, target_key)?
        {
            return Ok(self.miss_atom_for(dom_id));
        }

        let committed_ports = match spec.schedule {
            FixSchedule::Pull => self.run_definedness_pull(fix_id, &spec, target_key.clone())?,
            FixSchedule::Rounds => {
                self.run_definedness_rounds(fix_id, &spec, target_key.clone())?
            }
            FixSchedule::Chaotic { seed } => {
                self.run_definedness_chaotic(fix_id, &spec, target_key.clone(), seed)?
            }
        };

        // Flush committed port pushes in canonical key order so Pull, Rounds,
        // and Chaotic produce bit-identical traces and lineage maps.
        let mut ordered_pushes = Vec::new();
        let record_prov = self.provenance.is_some();
        let mut prov_keys: Vec<Value> = Vec::new();
        for (key, mut pushes) in committed_ports {
            if record_prov {
                prov_keys.push(key);
            }
            ordered_pushes.append(&mut pushes);
        }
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

        match self.lookup_defined_entry(fix_id, target_key) {
            Some(val) => Ok(val),
            None => Err(KernelError::UndefinedCycle {
                keys: vec![target_key.clone()],
            }
            .into()),
        }
    }

    fn read_definedness_spec(&self, fix_id: FamilyId) -> Result<DefinednessSpec, KernelError> {
        let Some(LazyFamilyNode::DefinednessFix {
            self_var,
            key_var,
            domain,
            step,
            captures,
            schedule,
            ..
        }) = self.families.get(fix_id)
        else {
            return Err(KernelError::NotYetRunnable("fix"));
        };
        Ok(DefinednessSpec {
            self_var: *self_var,
            key_var: *key_var,
            domain: *domain,
            step: *step,
            captures: captures.clone(),
            schedule: *schedule,
        })
    }

    fn lookup_defined_entry(&self, fix_id: FamilyId, key: &Value) -> Option<Value> {
        let LazyFamilyNode::DefinednessFix { defined, .. } = self.families.get(fix_id)? else {
            return None;
        };
        defined.get(key).cloned()
    }

    fn insert_defined_entry(&mut self, fix_id: FamilyId, key: Value, val: Value) {
        if let Some(LazyFamilyNode::DefinednessFix { defined, .. }) = self.families.get_mut(fix_id)
        {
            defined.insert(key, val);
        }
    }

    /// Evaluates one candidate key `key` of `fix_id` inside a rollback-capable
    /// port transaction. On `UndefinedDep`, rolls back all uncommitted port
    /// pushes cleanly and returns `Ok(AttemptResult::Deferred(dep))`.
    fn attempt_definedness_key(
        &mut self,
        fix_id: FamilyId,
        spec: &DefinednessSpec,
        key: &Value,
    ) -> Result<AttemptResult, EvalBreak> {
        self.consume_fuel()?;
        let tx_mark = self.ports.begin_tx();
        let saved_env = std::mem::replace(&mut self.env, spec.captures.clone());
        self.env.insert(spec.self_var, Value::Lazy(fix_id));
        self.env.insert(spec.key_var, key.clone());
        self.pure_stack.push(PureRegionCtx {
            kind: PureRegionKind::Fix,
            keypath: vec![key.clone()],
        });
        self.active_fixes.push(fix_id);

        let result = self.eval_term_internal(spec.step);

        self.active_fixes.pop();
        self.pure_stack.pop();
        self.env = saved_env;

        match result {
            Ok(EvalOutcome::Value(val)) => {
                let pushes = self.ports.take_tx(tx_mark);
                Ok(AttemptResult::Defined(val, pushes))
            }
            Ok(EvalOutcome::UndefinedDep {
                fix_id: dep_fix,
                key: dep_key,
            }) => {
                self.ports.rollback_tx(tx_mark);
                if dep_fix == fix_id {
                    Ok(AttemptResult::Deferred(dep_key))
                } else {
                    Err(EvalBreak::UndefinedDep {
                        fix_id: dep_fix,
                        key: dep_key,
                    })
                }
            }
            Err(err) => {
                self.ports.rollback_tx(tx_mark);
                Err(EvalBreak::Err(err))
            }
        }
    }

    fn run_definedness_pull(
        &mut self,
        fix_id: FamilyId,
        spec: &DefinednessSpec,
        target: Value,
    ) -> Result<BTreeMap<Value, Vec<BufferedPush>>, EvalBreak> {
        let mut committed_ports: BTreeMap<Value, Vec<BufferedPush>> = BTreeMap::new();
        let mut stack: Vec<Value> = vec![target.clone()];
        let mut on_stack: FastHashSet<Value> = FastHashSet::default();
        on_stack.insert(target);

        while let Some(cur) = stack.last().cloned() {
            match self.attempt_definedness_key(fix_id, spec, &cur)? {
                AttemptResult::Defined(val, pushes) => {
                    self.insert_defined_entry(fix_id, cur.clone(), val);
                    if !pushes.is_empty() || self.provenance.is_some() {
                        committed_ports.insert(cur.clone(), pushes);
                    }
                    stack.pop();
                    on_stack.remove(&cur);
                }
                AttemptResult::Deferred(dep) => {
                    if on_stack.contains(&dep) {
                        let mut cycle_keys: Vec<Value> = on_stack.into_iter().collect();
                        cycle_keys.sort();
                        return Err(KernelError::UndefinedCycle { keys: cycle_keys }.into());
                    }
                    on_stack.insert(dep.clone());
                    stack.push(dep);
                }
            }
        }
        Ok(committed_ports)
    }

    fn run_definedness_rounds(
        &mut self,
        fix_id: FamilyId,
        spec: &DefinednessSpec,
        target: Value,
    ) -> Result<BTreeMap<Value, Vec<BufferedPush>>, EvalBreak> {
        let mut committed_ports: BTreeMap<Value, Vec<BufferedPush>> = BTreeMap::new();
        let mut cone: FastHashSet<Value> = FastHashSet::default();
        let mut waiters: FastHashMap<Value, Vec<Value>> = FastHashMap::default();
        let mut ready: Vec<Value> = Vec::new();
        let mut in_ready: FastHashSet<Value> = FastHashSet::default();

        cone.insert(target.clone());
        ready.push(target.clone());
        in_ready.insert(target);

        while !ready.is_empty() {
            let current_round = std::mem::take(&mut ready);
            in_ready.clear();
            let mut round_defined: Vec<(Value, Value, Vec<BufferedPush>)> = Vec::new();

            // Evaluate every ready entry against the frozen previous-round
            // `defined` map (zero-copy snapshot).
            for key in current_round {
                match self.attempt_definedness_key(fix_id, spec, &key)? {
                    AttemptResult::Defined(val, pushes) => {
                        round_defined.push((key, val, pushes));
                    }
                    AttemptResult::Deferred(dep) => {
                        waiters.entry(dep.clone()).or_default().push(key);
                        if self.lookup_defined_entry(fix_id, &dep).is_none()
                            && cone.insert(dep.clone())
                            && in_ready.insert(dep.clone())
                        {
                            ready.push(dep);
                        }
                    }
                }
            }

            for (k, val, pushes) in round_defined {
                self.insert_defined_entry(fix_id, k.clone(), val);
                if !pushes.is_empty() || self.provenance.is_some() {
                    committed_ports.insert(k.clone(), pushes);
                }
                cone.remove(&k);
                if let Some(woken) = waiters.remove(&k) {
                    for waiter in woken {
                        if cone.contains(&waiter) && in_ready.insert(waiter.clone()) {
                            ready.push(waiter);
                        }
                    }
                }
            }
        }

        if !cone.is_empty() {
            let mut keys: Vec<Value> = cone.into_iter().collect();
            keys.sort();
            return Err(KernelError::UndefinedCycle { keys }.into());
        }
        Ok(committed_ports)
    }

    fn run_definedness_chaotic(
        &mut self,
        fix_id: FamilyId,
        spec: &DefinednessSpec,
        target: Value,
        seed: u64,
    ) -> Result<BTreeMap<Value, Vec<BufferedPush>>, EvalBreak> {
        let mut committed_ports: BTreeMap<Value, Vec<BufferedPush>> = BTreeMap::new();
        let mut cone: FastHashSet<Value> = FastHashSet::default();
        let mut waiters: FastHashMap<Value, Vec<Value>> = FastHashMap::default();
        let mut ready_vec: Vec<Value> = Vec::new();
        let mut in_ready: FastHashSet<Value> = FastHashSet::default();
        let mut rng = SplitMix64::new(seed);

        cone.insert(target.clone());
        ready_vec.push(target.clone());
        in_ready.insert(target);

        while !ready_vec.is_empty() {
            let idx = usize::try_from(rng.next_u64()).unwrap_or(0) % ready_vec.len();
            let key = ready_vec.swap_remove(idx);
            in_ready.remove(&key);

            match self.attempt_definedness_key(fix_id, spec, &key)? {
                AttemptResult::Defined(val, pushes) => {
                    self.insert_defined_entry(fix_id, key.clone(), val);
                    if !pushes.is_empty() || self.provenance.is_some() {
                        committed_ports.insert(key.clone(), pushes);
                    }
                    cone.remove(&key);
                    if let Some(woken) = waiters.remove(&key) {
                        for waiter in woken {
                            if cone.contains(&waiter) && in_ready.insert(waiter.clone()) {
                                ready_vec.push(waiter);
                            }
                        }
                    }
                }
                AttemptResult::Deferred(dep) => {
                    waiters.entry(dep.clone()).or_default().push(key);
                    if self.lookup_defined_entry(fix_id, &dep).is_none()
                        && cone.insert(dep.clone())
                        && in_ready.insert(dep.clone())
                    {
                        ready_vec.push(dep);
                    }
                }
            }
        }

        if !cone.is_empty() {
            let mut keys: Vec<Value> = cone.into_iter().collect();
            keys.sort();
            return Err(KernelError::UndefinedCycle { keys }.into());
        }
        Ok(committed_ports)
    }

    /// Evaluates a read `fix_id[key]` when `fix_id` is currently active on
    /// `self.active_fixes`, returning either the defined value, the domain miss
    /// atom, or [`EvalOutcome::UndefinedDep`].
    pub(crate) fn lookup_active_fix_entry(
        &mut self,
        fix_id: FamilyId,
        key: &Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        if let Some(val) = self.lookup_defined_entry(fix_id, key) {
            return Ok(EvalOutcome::Value(val));
        }
        let domain = match self.families.get(fix_id) {
            Some(LazyFamilyNode::DefinednessFix { domain, .. }) => *domain,
            _ => None,
        };
        if let Some(dom_id) = domain
            && !self.family_contains_key(dom_id, key)?
        {
            return Ok(EvalOutcome::Value(self.miss_atom_for(dom_id)));
        }
        Ok(EvalOutcome::UndefinedDep {
            fix_id,
            key: key.clone(),
        })
    }

    /// Materializes a finite definedness `fix` family by resolving every key
    /// in its finite domain.
    pub(crate) fn materialize_definedness_fix(
        &mut self,
        fix_id: FamilyId,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        let domain = match self.families.get(fix_id) {
            Some(LazyFamilyNode::DefinednessFix { domain, .. }) => *domain,
            _ => return Err(KernelError::NotYetRunnable("fix").into()),
        };
        let Some(dom_id) = domain else {
            return Err(KernelError::UnboundedFamily("fix").into());
        };
        if self.families.is_unbounded(dom_id) {
            return Err(KernelError::UnboundedFamily("fix").into());
        }
        let dom_map = self.materialize_family_id(dom_id)?;
        let mut out = BTreeMap::new();
        let mut queue: VecDeque<Value> = dom_map.into_keys().collect();
        while let Some(k) = queue.pop_front() {
            let v = self.resolve_definedness_key(fix_id, &k)?;
            out.insert(k, v);
        }
        Ok(out)
    }
}

enum AttemptResult {
    Defined(Value, Vec<BufferedPush>),
    Deferred(Value),
}

pub(crate) fn restore_env_binding(
    env: &mut BTreeMap<SymId, Value>,
    key: SymId,
    prev: Option<Value>,
) {
    match prev {
        Some(old) => {
            env.insert(key, old);
        }
        None => {
            env.remove(&key);
        }
    }
}
