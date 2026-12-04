//! Deterministic in-memory test doubles for network (`net`), child process (`proc`),
//! and transactional `Store` ports (`R5-01a/test-doubles`, `design/03-06 §§6.2, 6.5, 6.8`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::net::SocketAddr;

use crate::iter_drop::ResourceFinalizerRegistry;
use crate::port_cap::{PortCaps, PortError, normalize_port_path};
use crate::port_net::NetError;
use crate::port_proc::{ProcError, RunOutput, SpawnSpec};
use crate::port_types::{IoReason, PortAck};
use crate::store::{Store, StoreError, StoreRow, StoreSchema, StoreTxn};

use super::fault::{FaultScript, FaultTarget};

fn map_net_cap(err: PortError) -> NetError {
    let (capability, target) = match err {
        PortError::PermissionDenied { capability, target } => (capability, target),
        other => ("net", other.to_string()),
    };
    NetError::PermissionDenied { capability, target }
}

fn map_proc_cap(err: PortError) -> ProcError {
    match err {
        PortError::PermissionDenied { capability, target } => {
            ProcError::PermissionDenied { capability, target }
        }
        other => ProcError::Io {
            op: "proc.cap",
            target: String::new(),
            reason: IoReason::BadName,
            text: other.to_string(),
        },
    }
}

/// Deterministic in-memory TCP/UDP network port test double.
#[derive(Clone, Debug, Default)]
pub struct MockNet {
    listeners: BTreeSet<SocketAddr>,
    connected: BTreeSet<SocketAddr>,
    inbound_tcp: BTreeMap<String, VecDeque<Vec<u8>>>,
    inbound_udp: BTreeMap<String, VecDeque<(String, Vec<u8>)>>,
    sent_tcp: Vec<(String, Vec<u8>)>,
    sent_udp: Vec<(String, Vec<u8>)>,
}

impl MockNet {
    /// Creates an empty in-memory network test double.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Enqueues an inbound TCP payload to be served to `tcp_recv(addr)`.
    pub fn enqueue_tcp_recv(&mut self, addr: &str, bytes: Vec<u8>) {
        self.inbound_tcp
            .entry(addr.to_owned())
            .or_default()
            .push_back(bytes);
    }

    /// Enqueues an inbound UDP datagram `(peer, bytes)` for `udp_recv(local_addr)`.
    pub fn enqueue_udp_recv(&mut self, local_addr: &str, peer: &str, bytes: Vec<u8>) {
        self.inbound_udp
            .entry(local_addr.to_owned())
            .or_default()
            .push_back((peer.to_owned(), bytes));
    }

    /// Records a capability-checked local TCP listener bind on `addr`.
    pub fn tcp_listen(
        &mut self,
        caps: &PortCaps,
        addr: SocketAddr,
        faults: &mut FaultScript,
    ) -> Result<PortAck, NetError> {
        caps.check_net_listen(addr).map_err(map_net_cap)?;
        let addr_s = addr.to_string();
        if let Some(fault) = faults.next_fault(FaultTarget::NetListen) {
            return Err(fault.to_net_error("net.listen", &addr_s));
        }
        self.listeners.insert(addr);
        Ok(PortAck::Ok)
    }

    /// Records a capability-checked outbound TCP connection to `addr`.
    pub fn tcp_connect(
        &mut self,
        caps: &PortCaps,
        addr: SocketAddr,
        faults: &mut FaultScript,
    ) -> Result<PortAck, NetError> {
        caps.check_net_connect(addr).map_err(map_net_cap)?;
        let addr_s = addr.to_string();
        if let Some(fault) = faults.next_fault(FaultTarget::NetConnect) {
            return Err(fault.to_net_error("net.connect", &addr_s));
        }
        self.connected.insert(addr);
        Ok(PortAck::Ok)
    }

    /// Sends outbound TCP payload bytes to `addr`, returning a [`PortAck`].
    pub fn tcp_send(
        &mut self,
        caps: &PortCaps,
        addr: SocketAddr,
        bytes: &[u8],
        faults: &mut FaultScript,
    ) -> Result<PortAck, NetError> {
        caps.check_net_connect(addr).map_err(map_net_cap)?;
        let addr_s = addr.to_string();
        if let Some(fault) = faults.next_fault(FaultTarget::NetSend) {
            return Ok(fault.to_port_ack());
        }
        self.sent_tcp.push((addr_s, bytes.to_vec()));
        Ok(PortAck::Ok)
    }

    /// Receives the next scripted inbound TCP frame from `addr`, enforcing `max_bytes`.
    pub fn tcp_recv(
        &mut self,
        caps: &PortCaps,
        addr: SocketAddr,
        max_bytes: usize,
        faults: &mut FaultScript,
    ) -> Result<Vec<u8>, NetError> {
        caps.check_net_connect(addr).map_err(map_net_cap)?;
        let addr_s = addr.to_string();
        if let Some(fault) = faults.next_fault(FaultTarget::NetRecv) {
            return Err(fault.to_net_error("net.recv", &addr_s));
        }
        let Some(frame) = self
            .inbound_tcp
            .get_mut(&addr_s)
            .and_then(VecDeque::pop_front)
        else {
            return Ok(Vec::new());
        };
        if frame.len() > max_bytes {
            return Err(NetError::BudgetExceeded {
                bytes: frame.len(),
                limit: max_bytes,
            });
        }
        Ok(frame)
    }

    /// Sends an outbound UDP datagram to `addr`, returning a [`PortAck`].
    pub fn udp_send(
        &mut self,
        caps: &PortCaps,
        addr: SocketAddr,
        bytes: &[u8],
        faults: &mut FaultScript,
    ) -> Result<PortAck, NetError> {
        caps.check_net_connect(addr).map_err(map_net_cap)?;
        let addr_s = addr.to_string();
        if let Some(fault) = faults.next_fault(FaultTarget::NetSend) {
            return Ok(fault.to_port_ack());
        }
        self.sent_udp.push((addr_s, bytes.to_vec()));
        Ok(PortAck::Ok)
    }

    /// Receives the next scripted inbound UDP datagram on `local`, enforcing `max_bytes`.
    pub fn udp_recv(
        &mut self,
        caps: &PortCaps,
        local: SocketAddr,
        max_bytes: usize,
        faults: &mut FaultScript,
    ) -> Result<(String, Vec<u8>), NetError> {
        caps.check_net_listen(local).map_err(map_net_cap)?;
        let local_s = local.to_string();
        if let Some(fault) = faults.next_fault(FaultTarget::NetRecv) {
            return Err(fault.to_net_error("net.udp_recv", &local_s));
        }
        let Some((peer, frame)) = self
            .inbound_udp
            .get_mut(&local_s)
            .and_then(VecDeque::pop_front)
        else {
            return Err(NetError::Io {
                op: "net.udp_recv",
                addr: local_s,
                reason: IoReason::Busy,
                text: "no scripted UDP datagram queued".to_owned(),
            });
        };
        if frame.len() > max_bytes {
            return Err(NetError::BudgetExceeded {
                bytes: frame.len(),
                limit: max_bytes,
            });
        }
        Ok((peer, frame))
    }

    /// Returns `true` iff `addr` is bound as a mock TCP listener.
    #[must_use]
    pub fn is_listening(&self, addr: SocketAddr) -> bool {
        self.listeners.contains(&addr)
    }

    /// Returns `true` iff `addr` was connected via `tcp_connect`.
    #[must_use]
    pub fn is_connected(&self, addr: SocketAddr) -> bool {
        self.connected.contains(&addr)
    }

    /// All outbound TCP frames sent so far.
    #[must_use]
    pub fn sent_tcp(&self) -> &[(String, Vec<u8>)] {
        &self.sent_tcp
    }

    /// All outbound UDP datagrams sent so far.
    #[must_use]
    pub fn sent_udp(&self) -> &[(String, Vec<u8>)] {
        &self.sent_udp
    }
}

/// Deterministic in-memory direct child process (`proc`) test double.
#[derive(Clone, Debug, Default)]
pub struct MockProc {
    scripted: BTreeMap<(String, Vec<String>), VecDeque<RunOutput>>,
    history: Vec<(String, Vec<String>)>,
}

impl MockProc {
    /// Creates an empty in-memory process test double.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Scripts one deterministic [`RunOutput`] response for `(executable, args)`.
    pub fn script_run(
        &mut self,
        executable: impl Into<String>,
        args: Vec<String>,
        output: RunOutput,
    ) {
        let raw = executable.into();
        let exe = normalize_port_path(&raw).unwrap_or(raw);
        self.scripted
            .entry((exe, args))
            .or_default()
            .push_back(output);
    }

    /// Runs a capability-checked direct child process against scripted responses.
    pub fn run(
        &mut self,
        caps: &PortCaps,
        spec: &SpawnSpec,
        faults: &mut FaultScript,
    ) -> Result<RunOutput, ProcError> {
        let env_keys: Vec<&str> = spec.env.keys().map(String::as_str).collect();
        let norm_exe = caps
            .check_proc_spawn(&spec.executable, &env_keys)
            .map_err(map_proc_cap)?;
        if let Some(ref cwd) = spec.cwd {
            caps.check_read_path(cwd).map_err(map_proc_cap)?;
        }
        if let Some(fault) = faults.next_fault(FaultTarget::ProcRun) {
            return Err(fault.to_proc_error("proc.run", &norm_exe));
        }
        let key = (norm_exe.clone(), spec.args.clone());
        let Some(output) = self.scripted.get_mut(&key).and_then(VecDeque::pop_front) else {
            return Err(ProcError::Io {
                op: "proc.run",
                target: norm_exe,
                reason: IoReason::NotFound,
                text: "no scripted child process output registered".to_owned(),
            });
        };
        let total_bytes = output.stdout.len().saturating_add(output.stderr.len());
        if let Some(limit) = spec.max_output_bytes
            && total_bytes > limit
        {
            return Err(ProcError::BudgetExceeded {
                bytes: total_bytes,
                limit,
            });
        }
        self.history.push((norm_exe, spec.args.clone()));
        Ok(output)
    }

    /// Ordered history of `(executable, args)` invocations executed on this double.
    #[must_use]
    pub fn invocations(&self) -> &[(String, Vec<String>)] {
        &self.history
    }
}

/// Deterministic fault-injecting test double delegating directly to real [`Store`],
/// [`StoreTxn`], and [`ResourceFinalizerRegistry`].
#[derive(Debug)]
pub struct MockStore {
    store: Store,
    registry: ResourceFinalizerRegistry<Store>,
}

impl MockStore {
    /// Creates an in-memory transactional store test double governed by `schema`.
    #[must_use]
    pub fn new(schema: StoreSchema) -> Self {
        Self {
            store: Store::new(schema),
            registry: ResourceFinalizerRegistry::new(),
        }
    }

    /// Borrowed reference to the underlying production [`Store`].
    #[must_use]
    pub const fn store(&self) -> &Store {
        &self.store
    }

    /// Mutable reference to the underlying production [`Store`].
    pub fn store_mut(&mut self) -> &mut Store {
        &mut self.store
    }

    /// Mutable reference to the Step-2 `onAbort` [`ResourceFinalizerRegistry`].
    pub fn registry_mut(&mut self) -> &mut ResourceFinalizerRegistry<Store> {
        &mut self.registry
    }

    /// Reads `key` from the underlying store, honoring any scripted `StoreGet` fault.
    pub fn get(&self, key: &str, faults: &mut FaultScript) -> Result<&StoreRow, StoreError> {
        if let Some(fault) = faults.next_fault(FaultTarget::StoreGet) {
            return Err(fault.to_store_error(key));
        }
        self.store.get(key)
    }

    /// Begins a real linear [`StoreTxn`] registered with Step-2 `onAbort(rollback)`.
    pub fn begin_txn(&mut self) -> Result<StoreTxn, StoreError> {
        StoreTxn::begin(&mut self.store, &mut self.registry)
    }

    /// Commits `txn` against the real store, honoring any scripted `StoreCommit` fault
    /// (such as `#collision`, which cleanly rolls back `txn` before returning the error).
    pub fn commit_txn(
        &mut self,
        txn: StoreTxn,
        faults: &mut FaultScript,
    ) -> Result<u64, StoreError> {
        if let Some(fault) = faults.next_fault(FaultTarget::StoreCommit) {
            txn.rollback(&mut self.store, &mut self.registry)?;
            return Err(fault.to_store_error("scripted"));
        }
        txn.commit(&mut self.store, &mut self.registry)
    }

    /// Explicitly rolls back `txn`.
    pub fn rollback_txn(&mut self, txn: StoreTxn) -> Result<(), StoreError> {
        txn.rollback(&mut self.store, &mut self.registry)
    }

    /// Executes Step-2 zero-allocation `onAbort(rollback)` across all open transactions.
    pub fn abort_all(&mut self) -> usize {
        self.registry.release_all(&mut self.store)
    }
}
