//! Capability-checked TCP and UDP network port host with bounded buffer allocation,
//! non-blocking / timeout support, and zero-allocation [`crate::ResourceFinalizerRegistry`]
//! teardown (`R5-01a/net-proc`, `design/03-06 §6.2`, `design/05-06 §5`).

#![forbid(unsafe_code)]

mod deadline;
mod error;
mod registry;

use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::time::Duration;

use crate::heap::RtHeap;
use crate::iter_drop::{ResourceFinalizerRegistry, ResourceId};
use crate::port_cap::PortCaps;
use crate::port_types::{IoReason, MonotonicDeadline, retry_on_eintr};
use deadline::{
    tcp_connect_with_deadline, tcp_read_chunk_deadline, tcp_read_exact_deadline,
    tcp_write_all_deadline, udp_recv_from_deadline, udp_send_to_deadline,
};

pub use crate::port_cap::{HostPattern, NetGrant, PortRange};
pub use error::NetError;
use error::{check_alloc_budget, map_net_res};
pub use registry::{NetResourceTable, RegisteredNetHandle};

/// Owned capability-authorized TCP stream handle with bounded reads and framing helpers.
#[derive(Debug)]
pub struct TcpSocketHandle {
    pub(super) inner: TcpStream,
    peer_label: String,
    nonblocking: bool,
    read_timeout: Option<Duration>,
    write_timeout: Option<Duration>,
}

impl TcpSocketHandle {
    fn from_stream(stream: TcpStream, peer_label: String) -> Self {
        Self {
            inner: stream,
            peer_label,
            nonblocking: false,
            read_timeout: None,
            write_timeout: None,
        }
    }

    /// Returns the local bound socket address.
    pub fn local_addr(&self) -> Result<SocketAddr, NetError> {
        map_net_res(
            self.inner.local_addr(),
            "net.tcp.local_addr",
            &self.peer_label,
            false,
        )
    }

    /// Returns the remote peer socket address.
    pub fn peer_addr(&self) -> Result<SocketAddr, NetError> {
        map_net_res(
            self.inner.peer_addr(),
            "net.tcp.peer_addr",
            &self.peer_label,
            false,
        )
    }

    /// Enables or disables non-blocking mode (`WouldBlock` maps to [`IoReason::Busy`]).
    pub fn set_nonblocking(&mut self, nonblocking: bool) -> Result<(), NetError> {
        map_net_res(
            self.inner.set_nonblocking(nonblocking),
            "net.tcp.set_nonblocking",
            &self.peer_label,
            false,
        )?;
        self.nonblocking = nonblocking;
        Ok(())
    }

    /// Sets or clears the socket read timeout (expiration maps to [`NetError::Timeout`]).
    pub fn set_read_timeout(&mut self, dur: Option<Duration>) -> Result<(), NetError> {
        map_net_res(
            self.inner.set_read_timeout(dur),
            "net.tcp.set_read_timeout",
            &self.peer_label,
            false,
        )?;
        self.read_timeout = dur;
        Ok(())
    }

    /// Sets or clears the socket write timeout (expiration maps to [`NetError::Timeout`]).
    pub fn set_write_timeout(&mut self, dur: Option<Duration>) -> Result<(), NetError> {
        map_net_res(
            self.inner.set_write_timeout(dur),
            "net.tcp.set_write_timeout",
            &self.peer_label,
            false,
        )?;
        self.write_timeout = dur;
        Ok(())
    }

    /// Disables Nagle's algorithm (`TCP_NODELAY`) for low-latency framed transfers.
    pub fn set_nodelay(&self, nodelay: bool) -> Result<(), NetError> {
        map_net_res(
            self.inner.set_nodelay(nodelay),
            "net.tcp.set_nodelay",
            &self.peer_label,
            false,
        )
    }

    /// Writes all `bytes` retrying on `EINTR` under an absolute `CLOCK_MONOTONIC` deadline.
    pub fn write_all(&mut self, bytes: &[u8]) -> Result<(), NetError> {
        let timeout = (!self.nonblocking).then_some(self.write_timeout).flatten();
        let res = tcp_write_all_deadline(&mut self.inner, bytes, timeout);
        map_net_res(res, "net.tcp.write", &self.peer_label, timeout.is_some())
    }

    /// Reads up to `max_bytes` into a newly allocated buffer, enforcing `heap.remaining_budget()`
    /// before allocating. Returns an empty `Vec` on clean EOF.
    pub fn read_chunk_bounded(
        &mut self,
        max_bytes: usize,
        heap: Option<&RtHeap>,
    ) -> Result<Vec<u8>, NetError> {
        check_alloc_budget(max_bytes, max_bytes, heap)?;
        let mut buf = vec![0u8; max_bytes];
        let timeout = (!self.nonblocking).then_some(self.read_timeout).flatten();
        let res = tcp_read_chunk_deadline(&mut self.inner, &mut buf, timeout);
        let n = map_net_res(res, "net.tcp.read", &self.peer_label, timeout.is_some())?;
        buf.truncate(n);
        Ok(buf)
    }

    /// Writes a 4-byte little-endian length-prefixed frame followed by `payload`.
    pub fn write_frame(&mut self, payload: &[u8]) -> Result<(), NetError> {
        let Ok(len_u32) = u32::try_from(payload.len()) else {
            return Err(NetError::Io {
                op: "net.tcp.write_frame",
                addr: self.peer_label.clone(),
                reason: IoReason::TooLarge,
                text: "frame length exceeds u32::MAX".to_owned(),
            });
        };
        self.write_all(&len_u32.to_le_bytes())?;
        self.write_all(payload)
    }

    /// Reads one length-prefixed frame into a fresh `Vec<u8>`, enforcing both `max_bytes`
    /// and `heap.remaining_budget()` strictly before allocating the payload buffer.
    pub fn read_frame_bounded(
        &mut self,
        max_bytes: usize,
        heap: Option<&RtHeap>,
    ) -> Result<Vec<u8>, NetError> {
        let mut out = Vec::new();
        self.read_frame_into(&mut out, max_bytes, heap)?;
        Ok(out)
    }

    /// Reads one length-prefixed frame into reusable `buf`, checking `max_bytes` and
    /// `heap.remaining_budget()` strictly before resizing `buf`.
    pub fn read_frame_into(
        &mut self,
        buf: &mut Vec<u8>,
        max_bytes: usize,
        heap: Option<&RtHeap>,
    ) -> Result<usize, NetError> {
        let timeout = (!self.nonblocking).then_some(self.read_timeout).flatten();
        let deadline = timeout.map(MonotonicDeadline::after);
        let mut hdr = [0u8; 4];
        let hdr_res = tcp_read_exact_deadline(&mut self.inner, &mut hdr, deadline, timeout);
        map_net_res(
            hdr_res,
            "net.tcp.read_frame_hdr",
            &self.peer_label,
            timeout.is_some(),
        )?;
        let frame_len = u32::from_le_bytes(hdr) as usize;
        check_alloc_budget(frame_len, max_bytes, heap)?;
        buf.resize(frame_len, 0);
        let body_res = tcp_read_exact_deadline(&mut self.inner, buf, deadline, timeout);
        map_net_res(
            body_res,
            "net.tcp.read_frame_body",
            &self.peer_label,
            timeout.is_some(),
        )?;
        Ok(frame_len)
    }

    /// Shuts down read, write, or both halves of the TCP connection.
    pub fn shutdown(&self, how: Shutdown) -> Result<(), NetError> {
        map_net_res(
            self.inner.shutdown(how),
            "net.tcp.shutdown",
            &self.peer_label,
            false,
        )
    }
}

/// Owned capability-authorized TCP listener handle.
#[derive(Debug)]
pub struct TcpListenerHandle {
    inner: TcpListener,
    bind_label: String,
}

impl TcpListenerHandle {
    /// Returns the OS-assigned local bound address (useful after binding port `0`).
    pub fn local_addr(&self) -> Result<SocketAddr, NetError> {
        map_net_res(
            self.inner.local_addr(),
            "net.tcp.local_addr",
            &self.bind_label,
            false,
        )
    }

    /// Enables or disables non-blocking `accept` (`WouldBlock` maps to [`IoReason::Busy`]).
    pub fn set_nonblocking(&self, nonblocking: bool) -> Result<(), NetError> {
        map_net_res(
            self.inner.set_nonblocking(nonblocking),
            "net.tcp.set_nonblocking",
            &self.bind_label,
            false,
        )
    }

    /// Accepts one inbound TCP connection, retrying automatically on `EINTR`.
    pub fn accept(&self) -> Result<(TcpSocketHandle, SocketAddr), NetError> {
        let (stream, peer) = map_net_res(
            retry_on_eintr(|| self.inner.accept()),
            "net.tcp.accept",
            &self.bind_label,
            false,
        )?;
        Ok((TcpSocketHandle::from_stream(stream, peer.to_string()), peer))
    }
}

/// Owned capability-authorized UDP socket handle.
#[derive(Debug)]
pub struct UdpSocketHandle {
    inner: UdpSocket,
    bind_label: String,
    nonblocking: bool,
    read_timeout: Option<Duration>,
    write_timeout: Option<Duration>,
}

impl UdpSocketHandle {
    /// Returns the OS-assigned local bound UDP socket address.
    pub fn local_addr(&self) -> Result<SocketAddr, NetError> {
        map_net_res(
            self.inner.local_addr(),
            "net.udp.local_addr",
            &self.bind_label,
            false,
        )
    }

    /// Enables or disables non-blocking UDP I/O.
    pub fn set_nonblocking(&mut self, nonblocking: bool) -> Result<(), NetError> {
        map_net_res(
            self.inner.set_nonblocking(nonblocking),
            "net.udp.set_nonblocking",
            &self.bind_label,
            false,
        )?;
        self.nonblocking = nonblocking;
        Ok(())
    }

    /// Sets or clears the UDP receive timeout.
    pub fn set_read_timeout(&mut self, dur: Option<Duration>) -> Result<(), NetError> {
        map_net_res(
            self.inner.set_read_timeout(dur),
            "net.udp.set_read_timeout",
            &self.bind_label,
            false,
        )?;
        self.read_timeout = dur;
        Ok(())
    }

    /// Sets or clears the UDP send timeout.
    pub fn set_write_timeout(&mut self, dur: Option<Duration>) -> Result<(), NetError> {
        map_net_res(
            self.inner.set_write_timeout(dur),
            "net.udp.set_write_timeout",
            &self.bind_label,
            false,
        )?;
        self.write_timeout = dur;
        Ok(())
    }

    /// Sends one datagram to `target` after verifying [`PortCaps::check_net_connect`].
    pub fn send_to(
        &self,
        caps: &PortCaps,
        buf: &[u8],
        target: SocketAddr,
    ) -> Result<usize, NetError> {
        if caps.check_net_connect(target).is_err() {
            return Err(NetError::PermissionDenied {
                capability: "net.connect",
                target: target.to_string(),
            });
        }
        let timeout = (!self.nonblocking).then_some(self.write_timeout).flatten();
        let label = target.to_string();
        let res = udp_send_to_deadline(&self.inner, buf, target, timeout);
        map_net_res(res, "net.udp.send_to", &label, timeout.is_some())
    }

    /// Receives one datagram up to `max_bytes`, enforcing `heap.remaining_budget()` before
    /// allocating the receive buffer.
    pub fn recv_from_bounded(
        &self,
        max_bytes: usize,
        heap: Option<&RtHeap>,
    ) -> Result<(Vec<u8>, SocketAddr), NetError> {
        check_alloc_budget(max_bytes, max_bytes, heap)?;
        let mut buf = vec![0u8; max_bytes];
        let timeout = (!self.nonblocking).then_some(self.read_timeout).flatten();
        let res = udp_recv_from_deadline(&self.inner, &mut buf, timeout);
        let (n, peer) = map_net_res(
            res,
            "net.udp.recv_from",
            &self.bind_label,
            timeout.is_some(),
        )?;
        buf.truncate(n);
        Ok((buf, peer))
    }
}

/// Capability-checked TCP/UDP network port host enforcing [`PortCaps`].
#[derive(Clone, Debug)]
pub struct NetHost {
    caps: PortCaps,
}

impl NetHost {
    /// Creates a network host enforcing `caps`.
    #[must_use]
    pub const fn new(caps: PortCaps) -> Self {
        Self { caps }
    }

    /// Returns the active capability descriptor.
    #[must_use]
    pub const fn caps(&self) -> &PortCaps {
        &self.caps
    }

    /// Opens an outbound TCP connection to `addr` (optionally bounded by `timeout`),
    /// failing closed with [`NetError::PermissionDenied`] if not granted.
    pub fn connect(
        &self,
        addr: SocketAddr,
        timeout: Option<Duration>,
    ) -> Result<TcpSocketHandle, NetError> {
        if self.caps.check_net_connect(addr).is_err() {
            return Err(NetError::PermissionDenied {
                capability: "net.connect",
                target: addr.to_string(),
            });
        }
        let label = addr.to_string();
        let stream = map_net_res(
            tcp_connect_with_deadline(addr, timeout),
            "net.tcp.connect",
            &label,
            timeout.is_some(),
        )?;
        Ok(TcpSocketHandle::from_stream(stream, label))
    }

    fn check_listen_cap(&self, addr: SocketAddr) -> Result<(), NetError> {
        if self.caps.check_net_listen(addr).is_err() {
            return Err(NetError::PermissionDenied {
                capability: "net.listen",
                target: addr.to_string(),
            });
        }
        Ok(())
    }

    fn verify_bound_listen(
        &self,
        requested: SocketAddr,
        actual: std::io::Result<SocketAddr>,
        op: &'static str,
        label: &str,
    ) -> Result<(), NetError> {
        if requested.port() == 0 {
            let bound = map_net_res(actual, op, label, false)?;
            self.check_listen_cap(bound)?;
        }
        Ok(())
    }

    /// Binds a TCP listener on `addr` after verifying [`PortCaps::check_net_listen`]
    /// (and the OS-assigned local port when `addr.port() == 0`).
    pub fn listen(&self, addr: SocketAddr) -> Result<TcpListenerHandle, NetError> {
        self.check_listen_cap(addr)?;
        let label = addr.to_string();
        let inner = map_net_res(TcpListener::bind(addr), "net.tcp.listen", &label, false)?;
        self.verify_bound_listen(addr, inner.local_addr(), "net.tcp.local_addr", &label)?;
        Ok(TcpListenerHandle {
            inner,
            bind_label: label,
        })
    }

    /// Binds a UDP socket on `addr` after verifying [`PortCaps::check_net_listen`]
    /// (and the OS-assigned local port when `addr.port() == 0`).
    pub fn bind_udp(&self, addr: SocketAddr) -> Result<UdpSocketHandle, NetError> {
        self.check_listen_cap(addr)?;
        let label = addr.to_string();
        let inner = map_net_res(UdpSocket::bind(addr), "net.udp.bind", &label, false)?;
        self.verify_bound_listen(addr, inner.local_addr(), "net.udp.local_addr", &label)?;
        Ok(UdpSocketHandle {
            inner,
            bind_label: label,
            nonblocking: false,
            read_timeout: None,
            write_timeout: None,
        })
    }

    /// Connects and registers the TCP stream in `table` + `registry` with DAG dependencies `deps`.
    pub fn connect_registered(
        &self,
        addr: SocketAddr,
        timeout: Option<Duration>,
        deps: &[ResourceId],
        table: &mut NetResourceTable,
        registry: &mut ResourceFinalizerRegistry<NetResourceTable>,
    ) -> Result<RegisteredNetHandle, NetError> {
        let stream = self.connect(addr, timeout)?;
        table.register_tcp_stream(stream, deps, registry)
    }

    /// Binds and registers a TCP listener in `table` + `registry` with DAG dependencies `deps`.
    pub fn listen_registered(
        &self,
        addr: SocketAddr,
        deps: &[ResourceId],
        table: &mut NetResourceTable,
        registry: &mut ResourceFinalizerRegistry<NetResourceTable>,
    ) -> Result<RegisteredNetHandle, NetError> {
        let listener = self.listen(addr)?;
        table.register_tcp_listener(listener, deps, registry)
    }

    /// Accepts one connection from a registered listener and registers it as depending on `listener`,
    /// guaranteeing the child stream closes strictly before its listener in Step-2 DAG postorder.
    pub fn accept_registered(
        listener: RegisteredNetHandle,
        table: &mut NetResourceTable,
        registry: &mut ResourceFinalizerRegistry<NetResourceTable>,
    ) -> Result<(RegisteredNetHandle, SocketAddr), NetError> {
        let (stream, peer) = table.tcp_listener(listener)?.accept()?;
        let child = table.register_tcp_stream(stream, &[listener.resource_id()], registry)?;
        Ok((child, peer))
    }

    /// Binds and registers a UDP socket in `table` + `registry` with DAG dependencies `deps`.
    pub fn bind_udp_registered(
        &self,
        addr: SocketAddr,
        deps: &[ResourceId],
        table: &mut NetResourceTable,
        registry: &mut ResourceFinalizerRegistry<NetResourceTable>,
    ) -> Result<RegisteredNetHandle, NetError> {
        let udp = self.bind_udp(addr)?;
        table.register_udp_socket(udp, deps, registry)
    }
}
