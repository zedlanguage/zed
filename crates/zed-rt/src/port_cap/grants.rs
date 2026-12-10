//! Extended default-deny capability grants (`net_connect`, `net_listen`, `proc_spawn`,
//! `env`, `log`) and exact intersectional narrowing for [`PortCaps`] (`R5-01a/net-proc`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

use super::{PortError, normalize_port_path};

/// Inclusive TCP/UDP port range `[start, end]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortRange {
    /// Lowest permitted port number (inclusive).
    pub start: u16,
    /// Highest permitted port number (inclusive).
    pub end: u16,
}

impl PortRange {
    /// Constructs a validated inclusive port range, rejecting `start > end`.
    pub fn new(start: u16, end: u16) -> Result<Self, PortError> {
        if start > end {
            return Err(PortError::InvalidPath {
                path: format!("port_range({start}..={end})"),
            });
        }
        Ok(Self { start, end })
    }

    /// Grants exactly one port number.
    #[must_use]
    pub const fn single(port: u16) -> Self {
        Self {
            start: port,
            end: port,
        }
    }

    /// Grants any port (`0..=65535`, including OS-assigned port `0` for bind).
    #[must_use]
    pub const fn any() -> Self {
        Self {
            start: 0,
            end: u16::MAX,
        }
    }

    /// Grants standard unprivileged/ephemeral ports (`1024..=65535`).
    #[must_use]
    pub const fn ephemeral() -> Self {
        Self {
            start: 1024,
            end: u16::MAX,
        }
    }

    /// Returns `true` iff `port` lies inside `[self.start, self.end]`.
    #[must_use]
    pub const fn contains(self, port: u16) -> bool {
        port >= self.start && port <= self.end
    }

    /// Computes the exact intersection of two inclusive port ranges.
    #[must_use]
    pub fn intersect(self, other: Self) -> Option<Self> {
        let start = self.start.max(other.start);
        let end = self.end.min(other.end);
        (start <= end).then_some(Self { start, end })
    }
}

/// Validated network host or CIDR prefix matched by a [`NetGrant`].
///
/// Construct via [`HostPattern::ipv4_cidr`], [`HostPattern::ipv6_cidr`],
/// [`HostPattern::exact_host`], [`HostPattern::loopback_v4`], or [`HostPattern::loopback_v6`];
/// internal fields stay private so unmasked CIDRs, out-of-range prefix lengths, and
/// non-normalized hostnames are unrepresentable.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HostPattern(HostPatternKind);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum HostPatternKind {
    Ipv4Cidr { network: u32, prefix_len: u8 },
    Ipv6Cidr { network: u128, prefix_len: u8 },
    ExactHost(String),
}

const fn ipv4_mask(prefix_len: u8) -> u32 {
    if prefix_len == 0 {
        0
    } else if prefix_len >= 32 {
        u32::MAX
    } else {
        u32::MAX << (32 - prefix_len)
    }
}

const fn ipv6_mask(prefix_len: u8) -> u128 {
    if prefix_len == 0 {
        0
    } else if prefix_len >= 128 {
        u128::MAX
    } else {
        u128::MAX << (128 - prefix_len)
    }
}

impl HostPattern {
    /// Builds a normalized IPv4 CIDR pattern, rejecting `prefix_len > 32`.
    pub fn ipv4_cidr(addr: Ipv4Addr, prefix_len: u8) -> Result<Self, PortError> {
        if prefix_len > 32 {
            return Err(PortError::InvalidPath {
                path: format!("{addr}/{prefix_len}"),
            });
        }
        let network = u32::from(addr) & ipv4_mask(prefix_len);
        Ok(Self(HostPatternKind::Ipv4Cidr {
            network,
            prefix_len,
        }))
    }

    /// Builds a normalized IPv6 CIDR pattern, rejecting `prefix_len > 128`.
    pub fn ipv6_cidr(addr: Ipv6Addr, prefix_len: u8) -> Result<Self, PortError> {
        if prefix_len > 128 {
            return Err(PortError::InvalidPath {
                path: format!("{addr}/{prefix_len}"),
            });
        }
        let network = u128::from(addr) & ipv6_mask(prefix_len);
        Ok(Self(HostPatternKind::Ipv6Cidr {
            network,
            prefix_len,
        }))
    }

    /// Builds a validated exact hostname pattern (ASCII-lowercased).
    pub fn exact_host(host: &str) -> Result<Self, PortError> {
        if host.is_empty()
            || !host
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
        {
            return Err(PortError::InvalidPath {
                path: host.to_owned(),
            });
        }
        Ok(Self(HostPatternKind::ExactHost(host.to_ascii_lowercase())))
    }

    /// Exact IPv4 loopback address (`127.0.0.1/32`).
    #[must_use]
    pub const fn loopback_v4() -> Self {
        Self(HostPatternKind::Ipv4Cidr {
            network: u32::from_be_bytes([127, 0, 0, 1]),
            prefix_len: 32,
        })
    }

    /// Exact IPv6 loopback address (`::1/128`).
    #[must_use]
    pub const fn loopback_v6() -> Self {
        Self(HostPatternKind::Ipv6Cidr {
            network: 1,
            prefix_len: 128,
        })
    }

    /// Returns `true` iff `ip` is contained in this CIDR pattern.
    #[must_use]
    pub fn matches_ip(&self, ip: IpAddr) -> bool {
        match (&self.0, ip) {
            (
                HostPatternKind::Ipv4Cidr {
                    network,
                    prefix_len,
                },
                IpAddr::V4(v4),
            ) => (u32::from(v4) & ipv4_mask(*prefix_len)) == *network,
            (
                HostPatternKind::Ipv6Cidr {
                    network,
                    prefix_len,
                },
                IpAddr::V6(v6),
            ) => (u128::from(v6) & ipv6_mask(*prefix_len)) == *network,
            _ => false,
        }
    }

    /// Matches a textual host string (either parsed IP literal or exact case-folded hostname).
    #[must_use]
    pub fn matches_host(&self, host: &str) -> bool {
        match &self.0 {
            HostPatternKind::ExactHost(expected) => expected.eq_ignore_ascii_case(host),
            HostPatternKind::Ipv4Cidr { .. } | HostPatternKind::Ipv6Cidr { .. } => {
                host.parse::<IpAddr>().is_ok_and(|ip| self.matches_ip(ip))
            }
        }
    }

    /// Computes the exact intersection of two host/CIDR patterns.
    #[must_use]
    pub fn intersect(&self, other: &Self) -> Option<Self> {
        match (&self.0, &other.0) {
            (
                HostPatternKind::Ipv4Cidr {
                    network: n1,
                    prefix_len: p1,
                },
                HostPatternKind::Ipv4Cidr {
                    network: n2,
                    prefix_len: p2,
                },
            ) => {
                if *p1 <= *p2 {
                    ((*n2 & ipv4_mask(*p1)) == *n1).then_some(Self(HostPatternKind::Ipv4Cidr {
                        network: *n2,
                        prefix_len: *p2,
                    }))
                } else {
                    ((*n1 & ipv4_mask(*p2)) == *n2).then_some(Self(HostPatternKind::Ipv4Cidr {
                        network: *n1,
                        prefix_len: *p1,
                    }))
                }
            }
            (
                HostPatternKind::Ipv6Cidr {
                    network: n1,
                    prefix_len: p1,
                },
                HostPatternKind::Ipv6Cidr {
                    network: n2,
                    prefix_len: p2,
                },
            ) => {
                if *p1 <= *p2 {
                    ((*n2 & ipv6_mask(*p1)) == *n1).then_some(Self(HostPatternKind::Ipv6Cidr {
                        network: *n2,
                        prefix_len: *p2,
                    }))
                } else {
                    ((*n1 & ipv6_mask(*p2)) == *n2).then_some(Self(HostPatternKind::Ipv6Cidr {
                        network: *n1,
                        prefix_len: *p1,
                    }))
                }
            }
            (HostPatternKind::ExactHost(a), HostPatternKind::ExactHost(b)) if a == b => {
                Some(Self(HostPatternKind::ExactHost(a.clone())))
            }
            _ => None,
        }
    }

    /// Encodes this validated host or CIDR pattern into a canonical ASCII descriptor
    /// for standalone AOT grant tables (`v4:<ip>/<len>`, `v6:<ip>/<len>`, `h:<host>`).
    #[must_use]
    pub fn encode_str(&self) -> String {
        match &self.0 {
            HostPatternKind::Ipv4Cidr {
                network,
                prefix_len,
            } => format!("v4:{}/{prefix_len}", Ipv4Addr::from(*network)),
            HostPatternKind::Ipv6Cidr {
                network,
                prefix_len,
            } => format!("v6:{}/{prefix_len}", Ipv6Addr::from(*network)),
            HostPatternKind::ExactHost(host) => format!("h:{host}"),
        }
    }

    /// Decodes a canonical host/CIDR descriptor produced by [`Self::encode_str`],
    /// rejecting malformed addresses, out-of-range prefix lengths, and invalid hostnames.
    pub fn parse_str(raw: &str) -> Result<Self, PortError> {
        let invalid = || PortError::InvalidPath {
            path: raw.to_owned(),
        };
        if let Some(rest) = raw.strip_prefix("v4:") {
            let (addr_s, len_s) = rest.split_once('/').ok_or_else(invalid)?;
            let addr: Ipv4Addr = addr_s.parse().map_err(|_| invalid())?;
            let len: u8 = len_s.parse().map_err(|_| invalid())?;
            return Self::ipv4_cidr(addr, len);
        }
        if let Some(rest) = raw.strip_prefix("v6:") {
            let (addr_s, len_s) = rest.split_once('/').ok_or_else(invalid)?;
            let addr: Ipv6Addr = addr_s.parse().map_err(|_| invalid())?;
            let len: u8 = len_s.parse().map_err(|_| invalid())?;
            return Self::ipv6_cidr(addr, len);
        }
        if let Some(host) = raw.strip_prefix("h:") {
            return Self::exact_host(host);
        }
        Err(invalid())
    }
}

/// Capability grant authorizing network connect or listen/bind endpoints.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NetGrant {
    /// Allowed host or CIDR block.
    pub host: HostPattern,
    /// Allowed inclusive port range.
    pub ports: PortRange,
}

impl NetGrant {
    /// Constructs a network grant from `host` and `ports`.
    #[must_use]
    pub const fn new(host: HostPattern, ports: PortRange) -> Self {
        Self { host, ports }
    }

    /// Convenience grant for IPv4 loopback (`127.0.0.1/32`) over `ports`.
    #[must_use]
    pub const fn loopback_v4(ports: PortRange) -> Self {
        Self {
            host: HostPattern::loopback_v4(),
            ports,
        }
    }

    /// Convenience grant for IPv6 loopback (`::1/128`) over `ports`.
    #[must_use]
    pub const fn loopback_v6(ports: PortRange) -> Self {
        Self {
            host: HostPattern::loopback_v6(),
            ports,
        }
    }

    /// Returns `true` iff `addr` satisfies both host and port allowlists.
    #[must_use]
    pub fn matches_addr(&self, addr: SocketAddr) -> bool {
        self.host.matches_ip(addr.ip()) && self.ports.contains(addr.port())
    }

    /// Returns `true` iff `(host, port)` satisfies both host and port allowlists.
    #[must_use]
    pub fn matches_host_port(&self, host: &str, port: u16) -> bool {
        self.host.matches_host(host) && self.ports.contains(port)
    }

    /// Computes the exact intersection of two network grants.
    #[must_use]
    pub fn intersect(&self, other: &Self) -> Option<Self> {
        let host = self.host.intersect(&other.host)?;
        let ports = self.ports.intersect(other.ports)?;
        Some(Self { host, ports })
    }
}

/// Capability grant authorizing direct spawning of one absolute executable path
/// with an explicit allowlist of environment variable names.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProcGrant {
    /// Normalized absolute executable path (never shell-expanded).
    pub executable: String,
    /// Environment variable names allowed to be passed to this child process.
    pub allowed_env: BTreeSet<String>,
}

impl ProcGrant {
    /// Creates a process grant for normalized absolute `executable` with an empty env allowlist.
    pub fn new(executable: &str) -> Result<Self, PortError> {
        let norm = normalize_port_path(executable)?;
        if !norm.starts_with('/') || norm == "/" {
            return Err(PortError::InvalidPath {
                path: executable.to_owned(),
            });
        }
        Ok(Self {
            executable: norm,
            allowed_env: BTreeSet::new(),
        })
    }

    /// Permits environment variable `name` to be passed when spawning this executable.
    pub fn allow_env(mut self, name: &str) -> Result<Self, PortError> {
        self.allowed_env.insert(validate_env_name(name)?);
        Ok(self)
    }

    /// Computes the exact intersection of two process grants.
    #[must_use]
    pub fn intersect(&self, other: &Self) -> Option<Self> {
        if self.executable != other.executable {
            return None;
        }
        let allowed_env = self
            .allowed_env
            .intersection(&other.allowed_env)
            .cloned()
            .collect();
        Some(Self {
            executable: self.executable.clone(),
            allowed_env,
        })
    }
}

/// Validates an environment variable key (non-empty, ASCII printable, no `=` or NUL).
pub(crate) fn validate_env_name(name: &str) -> Result<String, PortError> {
    if name.is_empty()
        || !name
            .bytes()
            .all(|b| b.is_ascii_graphic() && b != b'=' && b != b'\0')
    {
        return Err(PortError::InvalidPath {
            path: name.to_owned(),
        });
    }
    Ok(name.to_owned())
}
