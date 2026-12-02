//! Deterministic fixpoint evaluation (`fix`): monotone lattice ascent and
//! definedness partial-map fixpoints under `Pull`, `Rounds`, and `Chaotic`
//! schedules with transactional port & cache rollback and single-pass
//! multi-dependency discovery.
//!
//! All three definedness schedules use multi-dependency discovery, waiter-count
//! wakeups (`O((V + E) log V)`), transactional rollback of port pushes and
//! memoized caches on `UndefinedDep`, and canonical key-order port commits so
//! values and port traces are bit-identical across schedules and interners.

use std::cmp::Ordering;
use std::collections::{BTreeMap, VecDeque};

use zed_hash::{FastHashMap, FastHashSet, SplitMix64};
use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::LazyFamilyNode;
use crate::fix_tx::{
    AttemptResult, CacheUndo, FixDiscovery, fix_pending_atom, restore_env_binding,
    value_contains_fix_pending,
};
use crate::port::{BufferedPush, PureRegionKind};
use crate::term::TermId;
use crate::value::{FamilyId, Value};
use crate::value_ord::canonical_value_cmp;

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

#[derive(Clone, Copy, Debug)]
pub(crate) struct DefinednessSpec {
    pub(crate) self_var: SymId,
    pub(crate) key_var: SymId,
    pub(crate) domain: Option<FamilyId>,
    pub(crate) step: TermId,
    pub(crate) schedule: FixSchedule,
}

enum PullStep {
    Try(Value),
    Retry(Value),
}

struct WaiterGraph {
    cone: FastHashSet<Value>,
    waiters: FastHashMap<Value, Vec<Value>>,
    remaining: FastHashMap<Value, usize>,
    in_ready: FastHashSet<Value>,
}

impl WaiterGraph {
    fn new(target: Value) -> (Self, Vec<Value>) {
        let mut cone = FastHashSet::default();
        let mut in_ready = FastHashSet::default();
        cone.insert(target.clone());
        in_ready.insert(target.clone());
        (
            Self {
                cone,
                waiters: FastHashMap::default(),
                remaining: FastHashMap::default(),
                in_ready,
            },
            vec![target],
        )
    }

    fn register_deferred(&mut self, key: Value, undef: Vec<Value>, ready: &mut Vec<Value>) {
        let mut uniq = Vec::with_capacity(undef.len());
        let mut seen = FastHashSet::default();
        for d in undef {
            if seen.insert(d.clone()) {
                uniq.push(d);
            }
        }
        self.remaining.insert(key.clone(), uniq.len());
        for dep in uniq {
            self.waiters
                .entry(dep.clone())
                .or_default()
                .push(key.clone());
            if self.cone.insert(dep.clone()) && self.in_ready.insert(dep.clone()) {
                ready.push(dep);
            }
        }
    }

    fn mark_defined(&mut self, key: &Value, ready: &mut Vec<Value>) {
        self.cone.remove(key);
        self.remaining.remove(key);
        if let Some(woken) = self.waiters.remove(key) {
            for waiter in woken {
                if let Some(rem) = self.remaining.get_mut(&waiter) {
                    *rem = rem.saturating_sub(1);
                    if *rem == 0
                        && self.cone.contains(&waiter)
                        && self.in_ready.insert(waiter.clone())
                    {
                        ready.push(waiter);
                    }
                }
            }
        }
    }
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
            self.push_pure_ctx(PureRegionKind::Fix, Vec::new(), false);
            let prev = self.env.insert(self_var, current.clone());
            let stepped = self.eval_term_internal(step_term);
            restore_env_binding(&mut self.env, self_var, prev);

            let next_raw = match stepped {
                Ok(EvalOutcome::Value(v)) => v,
                Ok(other @ EvalOutcome::UndefinedDep { .. }) => {
                    self.pop_pure_ctx();
                    return Ok(other);
                }
                Err(err) => {
                    self.pop_pure_ctx();
                    return Err(err);
                }
            };

            let joined_res =
                self.apply_value_call(join_val.clone(), vec![current.clone(), next_raw]);
            self.pop_pure_ctx();
            let joined = match joined_res? {
                EvalOutcome::Value(v) => v,
                other @ EvalOutcome::UndefinedDep { .. } => return Ok(other),
            };

            if joined == current {
                return Ok(EvalOutcome::Value(current));
            }
            current = joined;
        }
    }

    pub(crate) fn cmp_keys(&self, a: &Value, b: &Value) -> Ordering {
        match self.interner {
            Some(interner) => canonical_value_cmp(a, b, interner),
            None => a.cmp(b),
        }
    }

    pub(crate) fn sort_keys(&self, keys: &mut [Value]) {
        keys.sort_by(|a, b| self.cmp_keys(a, b));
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
        if self.in_fix_discovery() && value_contains_fix_pending(target_key) {
            return Ok(fix_pending_atom());
        }
        // Fast path BEFORE reading spec or cloning anything.
        if let Some(val) = self.lookup_defined_entry(fix_id, target_key) {
            return Ok(val);
        }
        // Defense-in-depth active-fix guard.
        if self.is_fix_active(fix_id) {
            return self.lookup_active_fix_value(fix_id, target_key);
        }
        let spec = self.read_definedness_spec(fix_id)?;

        // Domain membership check before entering the demanded cone.
        if let Some(dom_id) = spec.domain
            && !self.family_contains_key(dom_id, target_key)?
        {
            return Ok(self.miss_atom_for(dom_id));
        }

        let cone_journal_mark = self.cache_journal.len();
        self.tx_journal_depth += 1;
        let run_res = match spec.schedule {
            FixSchedule::Pull => self.run_definedness_pull(fix_id, spec, target_key.clone()),
            FixSchedule::Rounds => self.run_definedness_rounds(fix_id, spec, target_key.clone()),
            FixSchedule::Chaotic { seed } => {
                self.run_definedness_chaotic(fix_id, spec, target_key.clone(), seed)
            }
        };
        let committed_ports = match run_res {
            Ok(cp) => cp,
            Err(err) => {
                self.rollback_cache_journal(cone_journal_mark);
                self.tx_journal_depth = self.tx_journal_depth.saturating_sub(1);
                return Err(err);
            }
        };

        self.finalize_definedness_cone(
            fix_id,
            spec,
            target_key,
            cone_journal_mark,
            committed_ports,
        )?;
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
            schedule: *schedule,
        })
    }

    pub(crate) fn lookup_defined_entry(&self, fix_id: FamilyId, key: &Value) -> Option<Value> {
        let LazyFamilyNode::DefinednessFix { defined, .. } = self.families.get(fix_id)? else {
            return None;
        };
        defined.get(key).cloned()
    }

    pub(crate) fn insert_defined_entry(&mut self, fix_id: FamilyId, key: Value, val: Value) {
        if let Some(LazyFamilyNode::DefinednessFix { defined, .. }) = self.families.get_mut(fix_id)
            && defined.insert(key.clone(), val).is_none()
            && self.tx_journal_depth > 0
        {
            self.cache_journal
                .push(CacheUndo::FixDefinedInsert(fix_id, key));
        }
    }

    /// Evaluates one candidate key `key` of `fix_id` inside a rollback-capable
    /// port + cache transaction with single-pass multi-dependency discovery.
    pub(crate) fn attempt_definedness_key(
        &mut self,
        fix_id: FamilyId,
        spec: DefinednessSpec,
        key: &Value,
    ) -> Result<AttemptResult, EvalBreak> {
        self.consume_fuel()?;
        if let Some(trace) = &mut self.fix_trace {
            trace.push(key.clone());
        }
        let tx_mark = self.ports.begin_tx();
        let journal_mark = self.cache_journal.len();
        self.tx_journal_depth += 1;
        let saved_outer_pending = self.outer_pending_count;
        let prev_disc = self.fix_discovery.replace(FixDiscovery::new(fix_id));
        let mut local_env = BTreeMap::new();
        local_env.insert(spec.self_var, Value::Lazy(fix_id));
        local_env.insert(spec.key_var, key.clone());
        let saved_env = std::mem::replace(&mut self.env, local_env);
        let mut kp = self
            .families
            .origin_keypaths
            .get(&fix_id)
            .cloned()
            .unwrap_or_default();
        kp.push(key.clone());
        self.active_cap_fids.push(Some(fix_id));
        self.push_pure_ctx(PureRegionKind::Fix, kp, true);
        self.active_fixes.push((fix_id, key.clone()));

        let result = self.eval_term_internal(spec.step);

        self.active_fixes.pop();
        self.pop_pure_ctx();
        self.active_cap_fids.pop();
        self.env = saved_env;
        let deps = self.fix_discovery.take().map_or_else(Vec::new, |d| d.deps);
        self.fix_discovery = prev_disc;
        self.outer_pending_count = saved_outer_pending;
        self.tx_journal_depth = self.tx_journal_depth.saturating_sub(1);
        self.finish_attempt_result(fix_id, tx_mark, journal_mark, deps, result)
    }

    fn run_definedness_pull(
        &mut self,
        fix_id: FamilyId,
        spec: DefinednessSpec,
        target: Value,
    ) -> Result<Vec<(Value, Vec<BufferedPush>)>, EvalBreak> {
        let mut committed_ports: Vec<(Value, Vec<BufferedPush>)> = Vec::new();
        let mut stack: Vec<PullStep> = vec![PullStep::Try(target)];
        let mut gray: FastHashSet<Value> = FastHashSet::default();

        while let Some(step) = stack.pop() {
            match step {
                PullStep::Retry(cur) => {
                    gray.remove(&cur);
                    stack.push(PullStep::Try(cur));
                }
                PullStep::Try(cur) => {
                    if self.lookup_defined_entry(fix_id, &cur).is_some() {
                        continue;
                    }
                    match self.attempt_definedness_key(fix_id, spec, &cur)? {
                        AttemptResult::Defined(val, pushes) => {
                            self.insert_defined_entry(fix_id, cur.clone(), val);
                            if !pushes.is_empty() || self.provenance.is_some() {
                                committed_ports.push((cur, pushes));
                            }
                        }
                        AttemptResult::Deferred(deps) => {
                            let mut undef = Vec::new();
                            for dep in deps {
                                if dep == cur || gray.contains(&dep) {
                                    gray.insert(cur);
                                    let mut cycle_keys: Vec<Value> = gray.into_iter().collect();
                                    self.sort_keys(&mut cycle_keys);
                                    return Err(
                                        KernelError::UndefinedCycle { keys: cycle_keys }.into()
                                    );
                                }
                                if self.lookup_defined_entry(fix_id, &dep).is_none() {
                                    undef.push(dep);
                                }
                            }
                            gray.insert(cur.clone());
                            stack.push(PullStep::Retry(cur));
                            for dep in undef.into_iter().rev() {
                                stack.push(PullStep::Try(dep));
                            }
                        }
                    }
                }
            }
        }
        Ok(committed_ports)
    }

    fn run_definedness_rounds(
        &mut self,
        fix_id: FamilyId,
        spec: DefinednessSpec,
        target: Value,
    ) -> Result<Vec<(Value, Vec<BufferedPush>)>, EvalBreak> {
        let mut committed_ports: Vec<(Value, Vec<BufferedPush>)> = Vec::new();
        let (mut wg, mut ready) = WaiterGraph::new(target);

        while !ready.is_empty() {
            let current_round = std::mem::take(&mut ready);
            wg.in_ready.clear();
            let mut round_defined: Vec<(Value, Value, Vec<BufferedPush>)> = Vec::new();

            for key in current_round {
                match self.attempt_definedness_key(fix_id, spec, &key)? {
                    AttemptResult::Defined(val, pushes) => {
                        round_defined.push((key, val, pushes));
                    }
                    AttemptResult::Deferred(deps) => {
                        let undef: Vec<Value> = deps
                            .into_iter()
                            .filter(|d| self.lookup_defined_entry(fix_id, d).is_none())
                            .collect();
                        wg.register_deferred(key, undef, &mut ready);
                    }
                }
            }

            for (k, val, pushes) in round_defined {
                self.insert_defined_entry(fix_id, k.clone(), val);
                if !pushes.is_empty() || self.provenance.is_some() {
                    committed_ports.push((k.clone(), pushes));
                }
                wg.mark_defined(&k, &mut ready);
            }
        }

        if !wg.cone.is_empty() {
            let mut keys: Vec<Value> = wg.cone.into_iter().collect();
            self.sort_keys(&mut keys);
            return Err(KernelError::UndefinedCycle { keys }.into());
        }
        Ok(committed_ports)
    }

    fn run_definedness_chaotic(
        &mut self,
        fix_id: FamilyId,
        spec: DefinednessSpec,
        target: Value,
        seed: u64,
    ) -> Result<Vec<(Value, Vec<BufferedPush>)>, EvalBreak> {
        let mut committed_ports: Vec<(Value, Vec<BufferedPush>)> = Vec::new();
        let (mut wg, mut ready_vec) = WaiterGraph::new(target);
        let mut rng = SplitMix64::new(seed);

        while !ready_vec.is_empty() {
            let idx = usize::try_from(rng.next_u64()).unwrap_or(0) % ready_vec.len();
            let key = ready_vec.swap_remove(idx);
            wg.in_ready.remove(&key);

            match self.attempt_definedness_key(fix_id, spec, &key)? {
                AttemptResult::Defined(val, pushes) => {
                    self.insert_defined_entry(fix_id, key.clone(), val);
                    if !pushes.is_empty() || self.provenance.is_some() {
                        committed_ports.push((key.clone(), pushes));
                    }
                    wg.mark_defined(&key, &mut ready_vec);
                }
                AttemptResult::Deferred(deps) => {
                    let undef: Vec<Value> = deps
                        .into_iter()
                        .filter(|d| self.lookup_defined_entry(fix_id, d).is_none())
                        .collect();
                    wg.register_deferred(key, undef, &mut ready_vec);
                }
            }
        }

        if !wg.cone.is_empty() {
            let mut keys: Vec<Value> = wg.cone.into_iter().collect();
            self.sort_keys(&mut keys);
            return Err(KernelError::UndefinedCycle { keys }.into());
        }
        Ok(committed_ports)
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
