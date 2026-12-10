//! Port boundary trait, commutation rules, and deterministic [`MemoryPorts`] test double.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use zed_intern::{Interner, SymId};

use crate::error::{BuiltinAtoms, KernelError};
use crate::port_policy::derive_interchangeable_int;
pub use crate::port_policy::{Commutes, PureRegionCtx, PureRegionKind, check_port_in_pure_regions};
use crate::value::Value;
use crate::value_ord::cmp_port_entry;

/// A single committed entry written to an output port.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PortEntry {
    /// Keypath of the evaluation site that produced the write.
    pub keypath: Vec<Value>,
    /// Optional explicit key (used by `#distinctKeys` keyed ports).
    pub key: Option<Value>,
    /// Written payload value.
    pub value: Value,
}

/// An uncommitted port push buffered during a speculative `fix` attempt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BufferedPush {
    /// Target output port.
    pub port: SymId,
    /// Entry keypath at the push site.
    pub keypath: Vec<Value>,
    /// Optional explicit key.
    pub key: Option<Value>,
    /// Value pushed to the port.
    pub value: Value,
}

/// Opaque transaction checkpoint returned by [`PortHost::begin_tx`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortTxMark(pub usize);

/// Trait abstracting external port reads, lookups, writes, and transactions.
pub trait PortHost {
    /// Returns the declared commutation class of `port`, or `None` if undeclared.
    fn commutes(&self, port: SymId) -> Option<Commutes>;

    /// Returns `true` if `port` is the diagnostic `log` port.
    fn is_log(&self, port: SymId) -> bool;

    /// Reads the whole value of input port `port` at evaluation `keypath`.
    fn read(&mut self, port: SymId, keypath: &[Value]) -> Result<Value, KernelError>;

    /// Looks up `key` in lookup port `port` at evaluation `keypath`.
    fn lookup(
        &mut self,
        port: SymId,
        key: &Value,
        keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError>;

    /// Pushes `value` (and optional `key`) to output port `port`.
    fn push(
        &mut self,
        port: SymId,
        key: Option<Value>,
        value: Value,
        keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError>;

    /// Starts a rollback-capable port transaction for a speculative `fix` step.
    fn begin_tx(&mut self) -> PortTxMark;

    /// Discards every push recorded since `mark` (invoked on `Stop::Undefined`).
    fn rollback_tx(&mut self, mark: PortTxMark);

    /// Pops buffered pushes since `mark` so `fix` can commit them in canonical key order.
    fn take_tx(&mut self, mark: PortTxMark) -> Vec<BufferedPush>;

    /// Replays a list of committed pushes into the active transaction or live log.
    fn apply_committed(
        &mut self,
        pushes: Vec<BufferedPush>,
        atoms: BuiltinAtoms,
    ) -> Result<(), KernelError>;

    /// Returns the remaining write capacity of a bounded output port, if known.
    fn remaining_capacity(&self, _port: SymId) -> Option<usize> {
        None
    }

    /// Reads an input port with optional interner for `#interchangeable` keypath hashing.
    fn read_with_interner(
        &mut self,
        port: SymId,
        keypath: &[Value],
        _interner: Option<&Interner>,
    ) -> Result<Value, KernelError> {
        self.read(port, keypath)
    }

    /// Looks up `key` with optional interner for `#interchangeable` keypath hashing.
    fn lookup_with_interner(
        &mut self,
        port: SymId,
        key: &Value,
        keypath: &[Value],
        atoms: BuiltinAtoms,
        _interner: Option<&Interner>,
    ) -> Result<Value, KernelError> {
        self.lookup(port, key, keypath, atoms)
    }

    /// Executes a synchronous port/store/policy call `(port, op, args) -> Value`.
    fn sync(
        &mut self,
        _port: SymId,
        _op: u32,
        _args: &[Value],
        _keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        Ok(Value::atom(atoms.io_error))
    }
}

#[derive(Clone, Debug)]
struct OutputPortState {
    commutes: Commutes,
    is_log: bool,
    capacity: Option<usize>,
    entries: Vec<PortEntry>,
    written_keys: BTreeSet<Value>,
}

/// Deterministic in-memory port host for reference evaluation, scripting, and `fix` rollback.
#[derive(Clone, Debug, Default)]
pub struct MemoryPorts {
    commutes_map: BTreeMap<SymId, Commutes>,
    inputs: BTreeMap<SymId, Value>,
    scripted_reads: BTreeMap<SymId, VecDeque<Value>>,
    lookups: BTreeMap<SymId, BTreeMap<Value, Value>>,
    interchangeable_seeds: BTreeMap<SymId, u64>,
    outputs: BTreeMap<SymId, OutputPortState>,
    scripted_acks: BTreeMap<SymId, VecDeque<Value>>,
    tx_stack: Vec<Vec<BufferedPush>>,
    pending_counts: BTreeMap<SymId, usize>,
}

impl MemoryPorts {
    /// Creates an empty in-memory port environment.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            commutes_map: BTreeMap::new(),
            inputs: BTreeMap::new(),
            scripted_reads: BTreeMap::new(),
            lookups: BTreeMap::new(),
            interchangeable_seeds: BTreeMap::new(),
            outputs: BTreeMap::new(),
            scripted_acks: BTreeMap::new(),
            tx_stack: Vec::new(),
            pending_counts: BTreeMap::new(),
        }
    }

    /// Registers a whole-value input port with its commutation class.
    pub fn add_input(&mut self, port: SymId, value: Value, commutes: Commutes) {
        self.commutes_map.insert(port, commutes);
        self.inputs.insert(port, value);
    }

    /// Enqueues a scripted FIFO read value for `port` (consumed ahead of static `inputs`).
    pub fn enqueue_read(&mut self, port: SymId, value: Value) {
        self.scripted_reads
            .entry(port)
            .or_default()
            .push_back(value);
    }

    /// Enqueues a scripted FIFO ack value (e.g. `#timeout`/`#ioError`) for `port` pushes.
    pub fn enqueue_ack(&mut self, port: SymId, ack: Value) {
        self.scripted_acks.entry(port).or_default().push_back(ack);
    }

    /// Registers a keyed lookup port (`#distinctKeys` by default).
    pub fn add_lookup(&mut self, port: SymId, table: BTreeMap<Value, Value>, commutes: Commutes) {
        self.commutes_map.insert(port, commutes);
        self.lookups.insert(port, table);
    }

    /// Registers an `#interchangeable` deterministic keypath-derived input port.
    pub fn add_interchangeable(&mut self, port: SymId, seed: u64) {
        self.commutes_map.insert(port, Commutes::Interchangeable);
        self.interchangeable_seeds.insert(port, seed);
    }

    /// Registers an output port with `commutes` and optional `capacity`.
    pub fn add_output(&mut self, port: SymId, commutes: Commutes, capacity: Option<usize>) {
        self.insert_output(port, commutes, false, capacity);
    }

    /// Registers the diagnostic `log` output port (allowed in `fold` and `fix`).
    pub fn add_log(&mut self, log_sym: SymId) {
        self.insert_output(log_sym, Commutes::Keypath, true, None);
    }

    fn insert_output(
        &mut self,
        port: SymId,
        commutes: Commutes,
        is_log: bool,
        capacity: Option<usize>,
    ) {
        self.commutes_map.insert(port, commutes);
        self.outputs.insert(
            port,
            OutputPortState {
                commutes,
                is_log,
                capacity,
                entries: Vec::new(),
                written_keys: BTreeSet::new(),
            },
        );
    }

    /// Returns the committed entries written to `port` in recording order.
    #[must_use]
    pub fn output_entries(&self, port: SymId) -> &[PortEntry] {
        self.outputs
            .get(&port)
            .map_or(&[], |s| s.entries.as_slice())
    }

    fn sorted_values(&self, port: SymId, interner: Option<&Interner>) -> Vec<Value> {
        let Some(state) = self.outputs.get(&port) else {
            return Vec::new();
        };
        let mut sorted = state.entries.clone();
        if matches!(
            state.commutes,
            Commutes::Keypath | Commutes::All | Commutes::DistinctKeys
        ) {
            match interner {
                Some(i) => sorted.sort_by(|a, b| cmp_port_entry(a, b, i)),
                None => sorted.sort(),
            }
        }
        sorted.into_iter().map(|entry| entry.value).collect()
    }

    /// Returns committed values written to `port` in canonical `(keypath, key, value)` order.
    #[must_use]
    pub fn canonical_values(&self, port: SymId) -> Vec<Value> {
        self.sorted_values(port, None)
    }

    /// Returns committed values for `port` canonically ordered via `interner`.
    #[must_use]
    pub fn canonical_values_with_interner(&self, port: SymId, interner: &Interner) -> Vec<Value> {
        self.sorted_values(port, Some(interner))
    }

    fn commit_single(
        &mut self,
        push: BufferedPush,
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        let state = self
            .outputs
            .get_mut(&push.port)
            .ok_or(KernelError::UnknownPort(push.port))?;
        if let Some(cap) = state.capacity
            && state.entries.len() >= cap
        {
            return Ok(Value::atom(atoms.full));
        }
        if state.commutes == Commutes::DistinctKeys
            && let Some(ref key) = push.key
            && state.written_keys.contains(key)
        {
            return Err(KernelError::DistinctKeysCollision {
                port: push.port,
                key: key.clone(),
            });
        }
        if let Some(ack) = self
            .scripted_acks
            .get_mut(&push.port)
            .and_then(VecDeque::pop_front)
            && ack != Value::atom(atoms.ok)
        {
            return Ok(ack);
        }
        if state.commutes == Commutes::DistinctKeys
            && let Some(ref key) = push.key
        {
            state.written_keys.insert(key.clone());
        }
        state.entries.push(PortEntry {
            keypath: push.keypath,
            key: push.key,
            value: push.value,
        });
        Ok(Value::atom(atoms.ok))
    }
}

impl PortHost for MemoryPorts {
    fn commutes(&self, port: SymId) -> Option<Commutes> {
        self.commutes_map.get(&port).copied()
    }

    fn is_log(&self, port: SymId) -> bool {
        self.outputs.get(&port).is_some_and(|state| state.is_log)
    }

    fn read(&mut self, port: SymId, keypath: &[Value]) -> Result<Value, KernelError> {
        self.read_with_interner(port, keypath, None)
    }

    fn read_with_interner(
        &mut self,
        port: SymId,
        keypath: &[Value],
        interner: Option<&Interner>,
    ) -> Result<Value, KernelError> {
        if let Some(&seed) = self.interchangeable_seeds.get(&port) {
            let val = derive_interchangeable_int(seed, keypath, interner);
            return Ok(Value::Int(val));
        }
        let scripted = self
            .scripted_reads
            .get_mut(&port)
            .and_then(VecDeque::pop_front);
        if let Some(val) = scripted {
            return Ok(val);
        }
        self.inputs
            .get(&port)
            .cloned()
            .ok_or(KernelError::UnknownPort(port))
    }

    fn lookup(
        &mut self,
        port: SymId,
        key: &Value,
        keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        self.lookup_with_interner(port, key, keypath, atoms, None)
    }

    fn lookup_with_interner(
        &mut self,
        port: SymId,
        key: &Value,
        keypath: &[Value],
        atoms: BuiltinAtoms,
        interner: Option<&Interner>,
    ) -> Result<Value, KernelError> {
        if let Some(&seed) = self.interchangeable_seeds.get(&port) {
            let mut full = Vec::with_capacity(keypath.len() + 1);
            full.extend_from_slice(keypath);
            full.push(key.clone());
            return Ok(Value::Int(derive_interchangeable_int(
                seed, &full, interner,
            )));
        }
        let table = self
            .lookups
            .get(&port)
            .ok_or(KernelError::UnknownPort(port))?;
        Ok(table
            .get(key)
            .cloned()
            .unwrap_or_else(|| Value::atom(atoms.not_found)))
    }

    fn push(
        &mut self,
        port: SymId,
        key: Option<Value>,
        value: Value,
        keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        let Some(state) = self.outputs.get(&port) else {
            return Err(KernelError::UnknownPort(port));
        };
        let pending = self.pending_counts.get(&port).copied().unwrap_or(0);
        if let Some(cap) = state.capacity
            && state.entries.len() + pending >= cap
        {
            return Ok(Value::atom(atoms.full));
        }
        let buffered = BufferedPush {
            port,
            keypath: keypath.to_vec(),
            key,
            value,
        };
        if let Some(tx_frame) = self.tx_stack.last_mut() {
            tx_frame.push(buffered);
            *self.pending_counts.entry(port).or_insert(0) += 1;
            return Ok(Value::atom(atoms.ok));
        }
        self.commit_single(buffered, atoms)
    }

    fn begin_tx(&mut self) -> PortTxMark {
        let mark = PortTxMark(self.tx_stack.len());
        self.tx_stack.push(Vec::new());
        mark
    }

    fn rollback_tx(&mut self, mark: PortTxMark) {
        while self.tx_stack.len() > mark.0 {
            if let Some(frame) = self.tx_stack.pop() {
                for push in frame {
                    if let Some(cnt) = self.pending_counts.get_mut(&push.port) {
                        *cnt = cnt.saturating_sub(1);
                    }
                }
            }
        }
    }

    fn take_tx(&mut self, mark: PortTxMark) -> Vec<BufferedPush> {
        let mut collected = Vec::new();
        while self.tx_stack.len() > mark.0 {
            if let Some(mut frame) = self.tx_stack.pop() {
                for push in &frame {
                    if let Some(cnt) = self.pending_counts.get_mut(&push.port) {
                        *cnt = cnt.saturating_sub(1);
                    }
                }
                frame.append(&mut collected);
                collected = frame;
            }
        }
        collected
    }

    fn apply_committed(
        &mut self,
        pushes: Vec<BufferedPush>,
        atoms: BuiltinAtoms,
    ) -> Result<(), KernelError> {
        if let Some(parent_tx) = self.tx_stack.last_mut() {
            for push in pushes {
                *self.pending_counts.entry(push.port).or_insert(0) += 1;
                parent_tx.push(push);
            }
            return Ok(());
        }
        for push in pushes {
            let port = push.port;
            let ack = self.commit_single(push, atoms)?;
            if ack != Value::atom(atoms.ok) {
                return Err(KernelError::PortAckMismatch { port, ack });
            }
        }
        Ok(())
    }

    fn remaining_capacity(&self, port: SymId) -> Option<usize> {
        let state = self.outputs.get(&port)?;
        let cap = state.capacity?;
        let used = state.entries.len() + self.pending_counts.get(&port).copied().unwrap_or(0);
        Some(cap.saturating_sub(used))
    }
}
