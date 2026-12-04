//! Zero-allocation Step-2 stop-release resource table for open TCP/UDP socket handles
//! registered with [`crate::ResourceFinalizerRegistry`] (`R5-01a/net-proc`).

#![forbid(unsafe_code)]

use std::net::Shutdown;

use crate::iter_drop::{ResourceFinalizerRegistry, ResourceId};

use super::{NetError, TcpListenerHandle, TcpSocketHandle, UdpSocketHandle};

enum NetSlot {
    TcpStream(TcpSocketHandle),
    TcpListener(TcpListenerHandle),
    UdpSocket(UdpSocketHandle),
}

impl NetSlot {
    fn close_no_alloc(self) {
        match self {
            Self::TcpStream(stream) => {
                let _ = stream.inner.shutdown(Shutdown::Both);
                drop(stream);
            }
            Self::TcpListener(listener) => drop(listener),
            Self::UdpSocket(udp) => drop(udp),
        }
    }
}

/// Lightweight handle referencing an open socket registered in [`NetResourceTable`]
/// and [`ResourceFinalizerRegistry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RegisteredNetHandle {
    slot: usize,
    resource_id: ResourceId,
}

impl RegisteredNetHandle {
    /// Returns the DAG finalizer [`ResourceId`] for dependency wiring and explicit release.
    #[must_use]
    pub const fn resource_id(self) -> ResourceId {
        self.resource_id
    }

    /// Returns the table slot index.
    #[must_use]
    pub const fn slot(self) -> usize {
        self.slot
    }
}

/// Owned table of open network handles closed in strict DAG postorder by
/// [`ResourceFinalizerRegistry::release_all`] with **zero heap allocation**.
#[derive(Default)]
pub struct NetResourceTable {
    slots: Vec<Option<NetSlot>>,
    open_count: usize,
    closed_count: usize,
}

impl NetResourceTable {
    /// Creates an empty network handle table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates a network handle table with pre-reserved slot capacity.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            slots: Vec::with_capacity(capacity),
            open_count: 0,
            closed_count: 0,
        }
    }

    /// Number of currently open (not yet released) socket handles.
    #[must_use]
    pub const fn open_count(&self) -> usize {
        self.open_count
    }

    /// Total number of socket handles closed through finalization so far.
    #[must_use]
    pub const fn closed_count(&self) -> usize {
        self.closed_count
    }

    /// Registers an open [`TcpSocketHandle`] with DAG dependencies `deps`.
    pub fn register_tcp_stream(
        &mut self,
        stream: TcpSocketHandle,
        deps: &[ResourceId],
        registry: &mut ResourceFinalizerRegistry<Self>,
    ) -> Result<RegisteredNetHandle, NetError> {
        self.register_slot("net.tcp_stream", NetSlot::TcpStream(stream), deps, registry)
    }

    /// Registers an open [`TcpListenerHandle`] with DAG dependencies `deps`.
    pub fn register_tcp_listener(
        &mut self,
        listener: TcpListenerHandle,
        deps: &[ResourceId],
        registry: &mut ResourceFinalizerRegistry<Self>,
    ) -> Result<RegisteredNetHandle, NetError> {
        self.register_slot(
            "net.tcp_listener",
            NetSlot::TcpListener(listener),
            deps,
            registry,
        )
    }

    /// Registers an open [`UdpSocketHandle`] with DAG dependencies `deps`.
    pub fn register_udp_socket(
        &mut self,
        udp: UdpSocketHandle,
        deps: &[ResourceId],
        registry: &mut ResourceFinalizerRegistry<Self>,
    ) -> Result<RegisteredNetHandle, NetError> {
        self.register_slot("net.udp_socket", NetSlot::UdpSocket(udp), deps, registry)
    }

    fn register_slot(
        &mut self,
        label: &'static str,
        entry: NetSlot,
        deps: &[ResourceId],
        registry: &mut ResourceFinalizerRegistry<Self>,
    ) -> Result<RegisteredNetHandle, NetError> {
        let slot = self.slots.len();
        let resource_id = registry.register(label, deps, move |tbl: &mut Self| {
            tbl.close_slot_no_alloc(slot);
        })?;
        self.slots.push(Some(entry));
        self.open_count += 1;
        Ok(RegisteredNetHandle { slot, resource_id })
    }

    /// Closes a single registered slot with zero heap allocation (invoked by finalizer).
    fn close_slot_no_alloc(&mut self, slot: usize) {
        if let Some(cell) = self.slots.get_mut(slot)
            && let Some(res) = cell.take()
        {
            res.close_no_alloc();
            self.open_count = self.open_count.saturating_sub(1);
            self.closed_count += 1;
        }
    }

    /// Returns a mutable reference to an open registered [`TcpSocketHandle`].
    pub fn tcp_stream_mut(
        &mut self,
        handle: RegisteredNetHandle,
    ) -> Result<&mut TcpSocketHandle, NetError> {
        match self.slots.get_mut(handle.slot).and_then(Option::as_mut) {
            Some(NetSlot::TcpStream(stream)) => Ok(stream),
            _ => Err(NetError::ClosedHandle { slot: handle.slot }),
        }
    }

    /// Returns a reference to an open registered [`TcpListenerHandle`].
    pub fn tcp_listener(
        &self,
        handle: RegisteredNetHandle,
    ) -> Result<&TcpListenerHandle, NetError> {
        match self.slots.get(handle.slot).and_then(Option::as_ref) {
            Some(NetSlot::TcpListener(listener)) => Ok(listener),
            _ => Err(NetError::ClosedHandle { slot: handle.slot }),
        }
    }

    /// Returns a reference to an open registered [`UdpSocketHandle`].
    pub fn udp_socket(&self, handle: RegisteredNetHandle) -> Result<&UdpSocketHandle, NetError> {
        match self.slots.get(handle.slot).and_then(Option::as_ref) {
            Some(NetSlot::UdpSocket(udp)) => Ok(udp),
            _ => Err(NetError::ClosedHandle { slot: handle.slot }),
        }
    }
}
