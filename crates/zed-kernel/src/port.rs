//! Port boundary trait, commutation enforcement, and deterministic in-memory
//! test double ([`MemoryPorts`]) with transactional rollback for `fix`.

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::FramedHasher;
use zed_intern::{Interner, SymId};
use zed_num::Int;

use crate::error::{BuiltinAtoms, KernelError};
use crate::value::Value;
use crate::value_ord::cmp_port_entry;

/// Declared commutation class of a port.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Commutes {
    /// Every pair of operations commutes regardless of order (`#all`).
    All,
    /// Operations may run in any order and draw results keyed by keypath (`#interchangeable`).
    Interchangeable,
    /// Output writes are ordered canonically by entry keypath (`#keypath`).
    Keypath,
    /// Reads commute; writes to distinct keys commute (`#distinctKeys`).
    DistinctKeys,
    /// No two operations commute (`#none`).
    None,
}

/// Pure region kind enclosing a port operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PureRegionKind {
    /// Family introduction (`fam`).
    Fam,
    /// Key/value reindex (`reindex`).
    Reindex,
    /// Domain filter (`discard`).
    Discard,
    /// Level reduction (`fold`).
    Fold,
    /// Fixpoint evaluation (`fix`).
    Fix,
}

/// Active pure-region context tracked on the evaluator stack.
#[derive(Clone, Debug)]
pub struct PureRegionCtx {
    /// Kind of enclosing pure region.
    pub kind: PureRegionKind,
    /// Entry keypath within this pure region (empty for `Fold` and `Fix`).
    pub keypath: Vec<Value>,
}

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

    /// Pops and returns all pushes recorded since `mark` so `fix` can commit
    /// them in canonical key order once the entry is defined.
    fn take_tx(&mut self, mark: PortTxMark) -> Vec<BufferedPush>;

    /// Replays a list of committed pushes into the active transaction or live log.
    fn apply_committed(
        &mut self,
        pushes: Vec<BufferedPush>,
        atoms: BuiltinAtoms,
    ) -> Result<(), KernelError>;
}

/// Validates whether a port operation is permitted inside all enclosing pure
/// regions in `pure_stack`.
pub fn check_port_in_pure_regions(
    pure_stack: &[PureRegionCtx],
    port: SymId,
    is_push: bool,
    ports: &dyn PortHost,
) -> Result<(), KernelError> {
    if pure_stack.is_empty() {
        return Ok(());
    }
    let commutes = ports.commutes(port).ok_or(KernelError::UnknownPort(port))?;
    let is_log = ports.is_log(port);

    for ctx in pure_stack {
        let allowed = match ctx.kind {
            PureRegionKind::Fam | PureRegionKind::Reindex | PureRegionKind::Discard => {
                if is_push {
                    is_log
                        || matches!(
                            commutes,
                            Commutes::All
                                | Commutes::Keypath
                                | Commutes::Interchangeable
                                | Commutes::DistinctKeys
                        )
                } else {
                    matches!(
                        commutes,
                        Commutes::All
                            | Commutes::Keypath
                            | Commutes::Interchangeable
                            | Commutes::DistinctKeys
                    )
                }
            }
            PureRegionKind::Fold | PureRegionKind::Fix => {
                if is_push {
                    is_log || matches!(commutes, Commutes::All)
                } else {
                    matches!(
                        commutes,
                        Commutes::All | Commutes::DistinctKeys | Commutes::Keypath
                    )
                }
            }
        };
        if !allowed {
            return Err(KernelError::DisallowedPortInPureRegion {
                port,
                commutes,
                region: ctx.kind,
            });
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
struct OutputPortState {
    commutes: Commutes,
    is_log: bool,
    capacity: Option<usize>,
    entries: Vec<PortEntry>,
    written_keys: BTreeSet<Value>,
}

/// Deterministic in-memory port host for reference evaluation and tests.
///
/// Supports input ports, lookup ports, `#interchangeable` keypath-derived
/// sources, `#all`/`#keypath`/`#distinctKeys`/`#none` output ports, the `log`
/// port, capacity bounds (`#full`), and nested rollback transactions for `fix`.
#[derive(Clone, Debug, Default)]
pub struct MemoryPorts {
    commutes_map: BTreeMap<SymId, Commutes>,
    inputs: BTreeMap<SymId, Value>,
    lookups: BTreeMap<SymId, BTreeMap<Value, Value>>,
    interchangeable_seeds: BTreeMap<SymId, u64>,
    outputs: BTreeMap<SymId, OutputPortState>,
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
            lookups: BTreeMap::new(),
            interchangeable_seeds: BTreeMap::new(),
            outputs: BTreeMap::new(),
            tx_stack: Vec::new(),
            pending_counts: BTreeMap::new(),
        }
    }

    /// Registers a whole-value input port with its commutation class.
    pub fn add_input(&mut self, port: SymId, value: Value, commutes: Commutes) {
        self.commutes_map.insert(port, commutes);
        self.inputs.insert(port, value);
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
        self.commutes_map.insert(port, commutes);
        self.outputs.insert(
            port,
            OutputPortState {
                commutes,
                is_log: false,
                capacity,
                entries: Vec::new(),
                written_keys: BTreeSet::new(),
            },
        );
    }

    /// Registers the diagnostic `log` output port (allowed in `fold` and `fix`).
    pub fn add_log(&mut self, log_sym: SymId) {
        self.commutes_map.insert(log_sym, Commutes::Keypath);
        self.outputs.insert(
            log_sym,
            OutputPortState {
                commutes: Commutes::Keypath,
                is_log: true,
                capacity: None,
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
            .map_or(&[], |state| state.entries.as_slice())
    }

    /// Returns committed values written to `port` ordered canonically by
    /// `(keypath, key, value)` for `#keypath` / `#all` trace comparison.
    #[must_use]
    pub fn canonical_values(&self, port: SymId) -> Vec<Value> {
        let Some(state) = self.outputs.get(&port) else {
            return Vec::new();
        };
        let mut sorted = state.entries.clone();
        if matches!(state.commutes, Commutes::Keypath | Commutes::All) {
            sorted.sort();
        }
        sorted.into_iter().map(|entry| entry.value).collect()
    }

    /// Returns committed values written to `port` ordered canonically by
    /// `(keypath, key, value)` using `interner` for interning-order-independent
    /// symbol comparison.
    #[must_use]
    pub fn canonical_values_with_interner(&self, port: SymId, interner: &Interner) -> Vec<Value> {
        let Some(state) = self.outputs.get(&port) else {
            return Vec::new();
        };
        let mut sorted = state.entries.clone();
        if matches!(state.commutes, Commutes::Keypath | Commutes::All) {
            sorted.sort_by(|a, b| cmp_port_entry(a, b, interner));
        }
        sorted.into_iter().map(|entry| entry.value).collect()
    }

    fn pending_count_for(&self, port: SymId) -> usize {
        self.pending_counts.get(&port).copied().unwrap_or(0)
    }

    fn dec_pending_for(&mut self, port: SymId) {
        if let Some(cnt) = self.pending_counts.get_mut(&port) {
            *cnt = cnt.saturating_sub(1);
        }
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
            && !state.written_keys.insert(key.clone())
        {
            return Err(KernelError::DistinctKeysCollision {
                port: push.port,
                key: key.clone(),
            });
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
        if let Some(&seed) = self.interchangeable_seeds.get(&port) {
            return Ok(Value::Int(derive_interchangeable_int(seed, keypath)));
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
        if let Some(&seed) = self.interchangeable_seeds.get(&port) {
            let mut full = Vec::with_capacity(keypath.len() + 1);
            full.extend_from_slice(keypath);
            full.push(key.clone());
            return Ok(Value::Int(derive_interchangeable_int(seed, &full)));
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
        let pending = self.pending_count_for(port);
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
                    self.dec_pending_for(push.port);
                }
            }
        }
    }

    fn take_tx(&mut self, mark: PortTxMark) -> Vec<BufferedPush> {
        let mut collected = Vec::new();
        while self.tx_stack.len() > mark.0 {
            if let Some(mut frame) = self.tx_stack.pop() {
                for push in &frame {
                    self.dec_pending_for(push.port);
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
            let _ = self.commit_single(push, atoms)?;
        }
        Ok(())
    }
}

fn derive_interchangeable_int(seed: u64, keypath: &[Value]) -> Int {
    let mut hasher = FramedHasher::with_domain("zed.kernel.interchangeable");
    hasher.write_u64(seed);
    hasher.write_u64(keypath.len() as u64);
    for component in keypath {
        let rendered = format!("{component:?}");
        hasher.write_str(&rendered);
    }
    let bytes = hasher.finish();
    let raw = bytes.as_bytes();
    let low = u64::from_le_bytes([
        raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
    ]);
    Int::from(i128::from(low))
}
