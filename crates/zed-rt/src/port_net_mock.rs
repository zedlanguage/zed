//! Deterministic in-memory loopback TCP/UDP socket table for [`crate::MockPortHost`]
//! and [`crate::MemoryPortHost`] (`R5-01a/net-proc`, `R5-01a/test-doubles`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};
use std::net::{IpAddr, Ipv4Addr, SocketAddr};

use crate::port_cap::{PortCaps, PortError};
use crate::port_host_ext::{io_err, not_found_handle, parse_sock_addr};

#[derive(Clone, Debug)]
enum MockNetSlot {
    TcpListener {
        addr: SocketAddr,
        pending: VecDeque<u64>,
    },
    TcpStream {
        local: SocketAddr,
        peer_handle: Option<u64>,
        inbox: VecDeque<Vec<u8>>,
    },
    Udp {
        addr: SocketAddr,
        inbox: VecDeque<(String, Vec<u8>)>,
    },
}

/// Deterministic in-memory loopback TCP/UDP socket table for [`crate::MockPortHost`]
/// and [`crate::MemoryPortHost`] (zero OS sockets).
#[derive(Clone, Debug, Default)]
pub(crate) struct MockNetTable {
    next_id: u64,
    next_ephemeral_port: u16,
    slots: BTreeMap<u64, MockNetSlot>,
    listeners_by_addr: BTreeMap<SocketAddr, u64>,
    udp_by_addr: BTreeMap<SocketAddr, u64>,
}

impl MockNetTable {
    fn alloc_id(&mut self) -> u64 {
        self.next_id = self.next_id.saturating_add(1);
        self.next_id
    }

    fn alloc_port(&mut self, requested: u16) -> u16 {
        if requested != 0 {
            return requested;
        }
        if self.next_ephemeral_port < 40_000 {
            self.next_ephemeral_port = 40_000;
        }
        let port = self.next_ephemeral_port;
        self.next_ephemeral_port = self.next_ephemeral_port.saturating_add(1);
        port
    }

    pub(crate) fn tcp_listen(&mut self, caps: &PortCaps, addr: &str) -> Result<u64, PortError> {
        let mut sock_addr = parse_sock_addr(addr, "net.tcp.listen")?;
        caps.check_net_listen(sock_addr)?;
        let bound_port = self.alloc_port(sock_addr.port());
        sock_addr.set_port(bound_port);
        caps.check_net_listen(sock_addr)?;
        let id = self.alloc_id();
        self.slots.insert(
            id,
            MockNetSlot::TcpListener {
                addr: sock_addr,
                pending: VecDeque::new(),
            },
        );
        self.listeners_by_addr.insert(sock_addr, id);
        Ok(id)
    }

    pub(crate) fn tcp_connect(&mut self, caps: &PortCaps, addr: &str) -> Result<u64, PortError> {
        let target = parse_sock_addr(addr, "net.tcp.connect")?;
        caps.check_net_connect(target)?;
        let local = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), self.alloc_port(0));
        let client_id = self.alloc_id();
        let peer_handle = if let Some(&lid) = self.listeners_by_addr.get(&target) {
            let server_id = self.alloc_id();
            self.slots.insert(
                server_id,
                MockNetSlot::TcpStream {
                    local: target,
                    peer_handle: Some(client_id),
                    inbox: VecDeque::new(),
                },
            );
            if let Some(MockNetSlot::TcpListener { pending, .. }) = self.slots.get_mut(&lid) {
                pending.push_back(server_id);
            }
            Some(server_id)
        } else {
            None
        };
        self.slots.insert(
            client_id,
            MockNetSlot::TcpStream {
                local,
                peer_handle,
                inbox: VecDeque::new(),
            },
        );
        Ok(client_id)
    }

    pub(crate) fn tcp_accept(&mut self, listener: u64) -> Result<u64, PortError> {
        match self.slots.get_mut(&listener) {
            Some(MockNetSlot::TcpListener { pending, .. }) => pending
                .pop_front()
                .ok_or_else(|| io_err("net.tcp.accept", "no pending loopback connection")),
            Some(_) => Err(io_err("net.tcp.accept", "handle is not a TCP listener")),
            None => Err(not_found_handle(listener)),
        }
    }

    pub(crate) fn tcp_send(&mut self, handle: u64, bytes: &[u8]) -> Result<usize, PortError> {
        let peer = match self.slots.get(&handle) {
            Some(MockNetSlot::TcpStream { peer_handle, .. }) => *peer_handle,
            Some(_) => return Err(io_err("net.tcp.send", "handle is not a TCP stream")),
            None => return Err(not_found_handle(handle)),
        };
        if let Some(pid) = peer
            && let Some(MockNetSlot::TcpStream { inbox, .. }) = self.slots.get_mut(&pid)
        {
            inbox.push_back(bytes.to_vec());
        }
        Ok(bytes.len())
    }

    pub(crate) fn tcp_recv(&mut self, handle: u64, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        let chunk = match self.slots.get_mut(&handle) {
            Some(MockNetSlot::TcpStream { inbox, .. }) => inbox.pop_front().unwrap_or_default(),
            Some(_) => return Err(io_err("net.tcp.recv", "handle is not a TCP stream")),
            None => return Err(not_found_handle(handle)),
        };
        if chunk.len() > max_bytes {
            return Err(PortError::BudgetExceeded {
                bytes: chunk.len(),
                limit: max_bytes,
            });
        }
        Ok(chunk)
    }

    pub(crate) fn local_addr(&self, handle: u64) -> Result<String, PortError> {
        let addr = match self.slots.get(&handle) {
            Some(MockNetSlot::TcpListener { addr, .. } | MockNetSlot::Udp { addr, .. }) => *addr,
            Some(MockNetSlot::TcpStream { local, .. }) => *local,
            None => return Err(not_found_handle(handle)),
        };
        Ok(addr.to_string())
    }

    pub(crate) fn udp_bind(&mut self, caps: &PortCaps, addr: &str) -> Result<u64, PortError> {
        let mut sock_addr = parse_sock_addr(addr, "net.udp.bind")?;
        caps.check_net_listen(sock_addr)?;
        let port = self.alloc_port(sock_addr.port());
        sock_addr.set_port(port);
        caps.check_net_listen(sock_addr)?;
        let id = self.alloc_id();
        self.slots.insert(
            id,
            MockNetSlot::Udp {
                addr: sock_addr,
                inbox: VecDeque::new(),
            },
        );
        self.udp_by_addr.insert(sock_addr, id);
        Ok(id)
    }

    pub(crate) fn udp_send_to(
        &mut self,
        caps: &PortCaps,
        handle: u64,
        addr: &str,
        bytes: &[u8],
    ) -> Result<usize, PortError> {
        let target = parse_sock_addr(addr, "net.udp.send_to")?;
        caps.check_net_connect(target)?;
        let sender = match self.slots.get(&handle) {
            Some(MockNetSlot::Udp { addr, .. }) => addr.to_string(),
            Some(_) => return Err(io_err("net.udp.send_to", "handle is not a UDP socket")),
            None => return Err(not_found_handle(handle)),
        };
        if let Some(&dst_id) = self.udp_by_addr.get(&target)
            && let Some(MockNetSlot::Udp { inbox, .. }) = self.slots.get_mut(&dst_id)
        {
            inbox.push_back((sender, bytes.to_vec()));
        }
        Ok(bytes.len())
    }

    pub(crate) fn udp_recv_from(
        &mut self,
        handle: u64,
        max_bytes: usize,
    ) -> Result<(String, Vec<u8>), PortError> {
        let Some(slot) = self.slots.get_mut(&handle) else {
            return Err(not_found_handle(handle));
        };
        let MockNetSlot::Udp { inbox, .. } = slot else {
            return Err(io_err("net.udp.recv_from", "handle is not a UDP socket"));
        };
        let Some((peer, payload)) = inbox.pop_front() else {
            return Err(io_err("net.udp.recv_from", "no UDP datagram queued"));
        };
        if payload.len() > max_bytes {
            return Err(PortError::BudgetExceeded {
                bytes: payload.len(),
                limit: max_bytes,
            });
        }
        Ok((peer, payload))
    }

    pub(crate) fn close(&mut self, handle: u64) -> Result<(), PortError> {
        match self.slots.remove(&handle) {
            Some(MockNetSlot::TcpListener { addr, .. }) => {
                self.listeners_by_addr.remove(&addr);
                Ok(())
            }
            Some(MockNetSlot::Udp { addr, .. }) => {
                self.udp_by_addr.remove(&addr);
                Ok(())
            }
            Some(MockNetSlot::TcpStream { .. }) => Ok(()),
            None => Err(not_found_handle(handle)),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use crate::iter_drop::{ResourceError, ResourceId};
    use crate::port_cap::{PortCaps, PortError};
    use crate::port_fs::FsError;
    use crate::port_host_ext::{
        map_fs_err, map_log_err, map_net_err, map_proc_err, mem_file_list, parse_sock_addr,
        proc_status_code,
    };
    use crate::port_log::LogError;
    use crate::port_net::NetError;
    use crate::port_proc::{ExitCode, OomCause, ProcError, ProcStatus};
    use crate::port_types::IoReason;

    #[test]
    fn host_ext_fs_net_error_mappers() {
        assert_eq!(proc_status_code(ProcStatus::Ok), 0);
        assert_eq!(proc_status_code(ProcStatus::Exit(ExitCode::from_u8(7))), 7);
        assert_eq!(proc_status_code(ProcStatus::Signal(9)), 137);
        assert_eq!(proc_status_code(ProcStatus::Timeout), 124);
        assert_eq!(
            proc_status_code(ProcStatus::OutOfMemory(OomCause::Limit)),
            137
        );
        assert!(parse_sock_addr("not-an-addr", "op").is_err());

        let res_err = ResourceError::UnknownResource { id: ResourceId(1) };
        assert!(matches!(
            map_fs_err(FsError::BudgetExceeded { bytes: 2, limit: 1 }),
            PortError::BudgetExceeded { .. }
        ));
        assert!(matches!(
            map_fs_err(FsError::PermissionDenied {
                capability: "fs",
                target: "x".into()
            }),
            PortError::PermissionDenied { .. }
        ));
        assert!(matches!(
            map_fs_err(FsError::Io {
                op: "r",
                path: "p".into(),
                reason: IoReason::NotFound,
                text: "n".into()
            }),
            PortError::NotFound { .. }
        ));
        assert!(matches!(
            map_fs_err(FsError::Io {
                op: "r",
                path: "p".into(),
                reason: IoReason::Busy,
                text: "b".into()
            }),
            PortError::Io { .. }
        ));
        let addr = "127.0.0.1:80".to_owned();
        assert!(matches!(
            map_net_err(NetError::PermissionDenied {
                capability: "n",
                target: "x".into()
            }),
            PortError::PermissionDenied { .. }
        ));
        assert!(matches!(
            map_net_err(NetError::BudgetExceeded { bytes: 2, limit: 1 }),
            PortError::BudgetExceeded { .. }
        ));
        assert!(matches!(
            map_net_err(NetError::Timeout {
                op: "c",
                addr: addr.clone()
            }),
            PortError::Io { .. }
        ));
        assert!(matches!(
            map_net_err(NetError::Io {
                op: "c",
                addr,
                reason: IoReason::Busy,
                text: "b".into()
            }),
            PortError::Io { .. }
        ));
        assert!(matches!(
            map_net_err(NetError::ClosedHandle { slot: 1 }),
            PortError::NotFound { .. }
        ));
        assert!(matches!(
            map_net_err(NetError::Resource(res_err)),
            PortError::Io { .. }
        ));
    }

    #[test]
    fn host_ext_proc_log_mappers_and_mem_file_list() {
        let res_err = ResourceError::UnknownResource { id: ResourceId(1) };
        assert!(matches!(
            map_proc_err(ProcError::PermissionDenied {
                capability: "p",
                target: "x".into()
            }),
            PortError::PermissionDenied { .. }
        ));
        assert!(matches!(
            map_proc_err(ProcError::BudgetExceeded { bytes: 2, limit: 1 }),
            PortError::BudgetExceeded { .. }
        ));
        assert!(matches!(
            map_proc_err(ProcError::Io {
                op: "s",
                target: "x".into(),
                reason: IoReason::NotFound,
                text: "n".into()
            }),
            PortError::NotFound { .. }
        ));
        assert!(matches!(
            map_proc_err(ProcError::Io {
                op: "s",
                target: "x".into(),
                reason: IoReason::Busy,
                text: "b".into()
            }),
            PortError::Io { .. }
        ));
        assert!(matches!(
            map_proc_err(ProcError::InvalidGrace),
            PortError::Io { .. }
        ));
        assert!(matches!(
            map_proc_err(ProcError::ClosedHandle { slot: 1 }),
            PortError::NotFound { .. }
        ));
        assert!(matches!(
            map_proc_err(ProcError::Resource(res_err)),
            PortError::Io { .. }
        ));
        assert!(matches!(
            map_log_err(LogError::PermissionDenied),
            PortError::PermissionDenied { .. }
        ));
        assert!(matches!(
            map_log_err(LogError::BudgetExceeded { bytes: 2, limit: 1 }),
            PortError::BudgetExceeded { .. }
        ));
        assert!(matches!(
            map_log_err(LogError::Io {
                op: "l",
                reason: IoReason::Busy,
                text: "b".into()
            }),
            PortError::Io { .. }
        ));
        let files = BTreeMap::from([("/a/x".into(), Vec::new()), ("rel/y".into(), Vec::new())]);
        if let Ok(caps) = PortCaps::deny_all().allow_read("/") {
            assert_eq!(
                mem_file_list(&caps, &files, "/").ok(),
                Some(vec!["a".into()])
            );
        }
        if let Ok(caps) = PortCaps::deny_all().allow_read(".") {
            assert_eq!(
                mem_file_list(&caps, &files, ".").ok(),
                Some(vec!["rel".into()])
            );
        }
    }
}
